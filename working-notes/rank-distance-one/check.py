from collections import Counter
from pathlib import Path
import json

example = json.loads(Path(__file__).with_name('evidence').joinpath('best.json').read_text())
a, b = example['A'], example['B']
assert a == sorted(set(a)) and b == sorted(set(b))
assert len(a) == len(b) == 41
assert max(abs(x-y) for x, y in zip(a, b)) == 1
counts = Counter(x+y for x in a for y in b)
assert all(counts[n] for n in range(560)) and not counts[560]
assert max(counts.values()) == 4
print('Positive translates cover [2,561], with cap 4 on all sums and rank distance 1.')
