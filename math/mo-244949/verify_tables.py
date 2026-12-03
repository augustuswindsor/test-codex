from pathlib import Path
import collections
import csv
import re

base = Path(__file__).resolve().parent
for label in ('6x6', '5x7', '6x7'):
    verdicts = {}
    for line in (base/f'thresholds-{label}.txt').read_text().splitlines():
        if line.startswith('threshold='):
            threshold = int(line.split()[0].split('=')[1])
        else:
            row = re.fullmatch(r'  (\d+),(\d+) orbit=(\d+) reaches=(\d+)', line)
            if row:
                a,b,count,outcome = map(int,row.groups())
                verdicts[a,b,threshold] = (count,bool(outcome))
    histogram = collections.Counter()
    with (base/f'openings-{label}.csv').open() as file:
        for row in csv.DictReader(file):
            a,b,count,v = (int(row[k]) for k in ('a','b','multiplicity','value'))
            assert verdicts[a,b,v] == (count,True)
            assert verdicts[a,b,v+1] == (count,False)
            histogram[v] += count
    h,w = map(int,label.split('x'))
    assert sum(histogram.values()) == h*(w-1)+(h-1)*w
    print(label,dict(sorted(histogram.items())))
