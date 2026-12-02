using System;
using System.Collections.Generic;
using System.Numerics;

// Independent implementation using direct ring coordinates and a bit set of used sums.
public static class SpiralCrosscheck {
    private sealed class LineSums {
        private byte[] count = new byte[65536];
        private ulong[] bits = new ulong[1025];
        private void Grow(int value) {
            if (value < count.Length) return;
            int size = count.Length;
            while (size <= value) size *= 2;
            Array.Resize(ref count, size);
            Array.Resize(ref bits, size / 64 + 1);
        }
        public void Add(int x) {
            Grow(x);
            if (count[x]++ == 0) bits[x >> 6] |= 1UL << (x & 63);
        }
        public void Remove(int x) {
            if (x == 0) return;
            if (count[x] == 0) throw new Exception("Missing old sum");
            if (--count[x] == 0) bits[x >> 6] &= ~(1UL << (x & 63));
        }
        private ulong Window(int x) {
            int word = x >> 6, shift = x & 63;
            if (word >= bits.Length) return 0;
            ulong result = bits[word] >> shift;
            if (shift != 0 && word + 1 < bits.Length) result |= bits[word + 1] << (64 - shift);
            return result;
        }
        public int FirstFreeOffset(int row, int col) {
            for (int offset = 1;; offset += 64) {
                ulong free = ~(Window(row + offset) | Window(col + offset));
                if (free != 0) return offset + BitOperations.TrailingZeroCount(free);
            }
        }
    }

    public static string Run(int limit) {
        if (limit < 2 || limit > 1000000000) throw new ArgumentOutOfRangeException(nameof(limit));
        int bound = (int)Math.Ceiling(Math.Sqrt(limit)) + 2;
        var rows = new int[2 * bound + 1];
        var cols = new int[2 * bound + 1];
        var sums = new LineSums();
        rows[bound] = cols[bound] = 1;
        sums.Add(1); sums.Add(1);
        var first = new SortedDictionary<int,int>();
        first.Add(1,1);
        var seen = new HashSet<int>{1};
        uint hash = unchecked((2166136261U ^ 1U) * 16777619U);
        int n = 1, max = 1;
        for (int ring = 1; n < limit; ring++) {
            int length = 2 * ring;
            int last = (length + 1) * (length + 1);
            while (n < last && n < limit) {
                n++;
                int side = Math.DivRem(last - n, length, out int offset);
                int x, y;
                switch (side) {
                    case 0: x=ring-offset; y=-ring; break;
                    case 1: x=-ring; y=-ring+offset; break;
                    case 2: x=-ring+offset; y=ring; break;
                    default: x=ring; y=ring-offset; break;
                }
                int row = rows[bound+y], col = cols[bound+x];
                if (row == col) throw new Exception("Equal starting sums");
                sums.Remove(row); sums.Remove(col);
                int v = sums.FirstFreeOffset(row,col);
                sums.Add(rows[bound+y] = row + v);
                sums.Add(cols[bound+x] = col + v);
                if (seen.Add(v)) first.Add(v,n);
                if (v > max) max = v;
                hash = unchecked((hash ^ (uint)v) * 16777619U);
            }
        }
        int missing = 1;
        while (seen.Contains(missing)) missing++;
        return System.Text.Json.JsonSerializer.Serialize(new {limit, leastMissing=missing, distinctTerms=seen.Count, maxTerm=max, maxFirstIndex=first[max], wholePrefixFingerprint32=hash.ToString("x8"), firstOccurrences=first});
    }
}
