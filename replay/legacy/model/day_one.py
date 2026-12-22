"""Generate the three coordinate graphs for the boundary examples."""
import json
from math import comb

from geometry import generate


def allowed(degrees, capacities):
    limits = [cap + (2 if i in (0, len(capacities) - 1) else 3)
              for i, cap in enumerate(capacities)]
    return all(deg <= limit for deg, limit in zip(degrees, limits, strict=True))


def record(graph, bottom, top):
    m, n = len(bottom) - 1, len(top) - 1
    if len(graph) != comb(m + n, m):
        raise ValueError("coordinate graph size")
    for word, (_, _, neighbors) in graph.items():
        if word in neighbors or any(word not in graph[w][2] for w in neighbors):
            raise ValueError("invalid undirected flip")
    vertices = {word: {"bottom": b, "top": t} for word, (b, t, _) in sorted(graph.items())
                if allowed(b, bottom) and allowed(t, top)}
    edges = sorted((w, v) for w in vertices for v in graph[w][2] if v in vertices and w < v)
    remaining = set(vertices)
    components = []
    while remaining:
        start = min(remaining)
        component = {start}
        todo = [start]
        while todo:
            v = todo.pop()
            new = (set(graph[v][2]) & remaining) - component
            component.update(new)
            todo.extend(new)
        components.append(sorted(component))
        remaining.difference_update(component)
    return dict(m=m, n=n, b=bottom, a=top, triangulations=len(graph),
                unrestricted_edges=sum(len(row[2]) for row in graph.values()) // 2,
                vertices=vertices, edges=edges, components=components)


def main():
    cases = []
    for caps in [((2, 0, 2), (2, 1, 2)), ((4, 1, 4, 1, 4),)]:
        graph = generate(len(caps[0]) - 1, len(caps[0]) - 1)
        cases.extend(record(graph, cap, cap) for cap in caps)
    print(json.dumps(dict(word_order="B = bottom unit edge, T = top unit edge, left to right",
                          cases=cases), indent=2))


if __name__ == "__main__":
    main()
