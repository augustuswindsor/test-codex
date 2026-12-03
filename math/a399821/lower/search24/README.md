# Construction of the 2,739-site pattern

Both input patterns span 27,334 and have gaps at most 24. A search over omitted residue classes found a 2,738-site pattern near an earlier 2,734-site construction. Choosing missing residues from the two configurations prime by prime gave a third pattern with 2,739 sites. The exact integer output and the formal proof can both be checked without the optimization software. [Witness](../gap24-2739.txt) · [Lean receipt](../gap24-2739-checked.json)

The following commands describe the search from this directory. The 2,738-point input is included so that the final recombination can be run separately. The first search used MSVC 19.44 and its standard-library shuffle. A different C++ library may produce a different search path. Recombination used SciPy 1.17.1 and HiGHS 1.12.0 with one solver thread.

```sh
python freeze.py ../gap24-2734.txt frozen43.txt 43
c++ -O3 -std=c++17 lookahead.cpp -o lookahead
./lookahead frozen43.txt regenerated-2738.txt 43 1536 30884905
python recombine.py ../gap24-2734.txt frozen43-beam1536.txt regenerated-2739.txt 65 3150 3 449
python ../verify.py
```
