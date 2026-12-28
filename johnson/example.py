"""Count paths for the instance in Lü and Liu, arXiv:2609.12617, p. 15."""
from functools import cache
from itertools import combinations

removed = set("123 134 146 345 356 456".split())
vertices = {"".join(t) for t in combinations("123456", 3)}
live = frozenset(vertices - removed)
start, end = "235", "245"


def adjacent(a, b):
    return len(set(a) & set(b)) == 2


@cache
def count(a, remaining):
    if not remaining:
        return int(adjacent(a, end))
    return sum(count(v, remaining - {v}) for v in remaining if adjacent(a, v))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    left = live - {start, end}
    print(count(start, left), "paths")
    path = [start]
    while left:
        a = path[-1]
        b = next(v for v in sorted(left) if adjacent(a, v) and count(v, left - {v}))
        path.append(b)
        left = left - {b}
    path.append(end)
    assert len(path) == 14 and set(path) == live
    assert all(adjacent(a, b) for a, b in zip(path, path[1:]))
    print(*path)
