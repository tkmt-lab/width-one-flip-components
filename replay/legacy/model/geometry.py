"""Coordinate flip graph for the strip with bottom length m and top length n.

generate(m, n) returns {word: (bottom_degrees, top_degrees, neighbors)}.
All edges, including the boundary, contribute to the degrees.
"""

from collections import Counter, defaultdict
from itertools import combinations


def orient(p, q, r):
    """Signed double area, exact for lattice points."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def triangle(p, q, r):
    """Canonical CCW face with its least vertex first."""
    a, b, c = sorted((p, q, r))
    area = orient(a, b, c)
    if area == 0:
        raise ValueError("collinear face")
    return (a, b, c) if area > 0 else (a, c, b)


def directed_edges(face):
    a, b, c = face
    return ((a, b), (b, c), (c, a))


def disjoint_interiors(first, second):
    # The separating axis for two convex polygons can be chosen normal to an edge.
    for face, other in ((first, second), (second, first)):
        for p, q in directed_edges(face):
            if all(orient(p, q, r) <= 0 for r in other):
                return True
    return False


def tilings(bottom, top):
    choices = []
    for rail, opposite in ((bottom, top), (top, bottom)):
        for p, q in zip(rail, rail[1:]):
            choices.append([triangle(p, q, r) for r in opposite])
    faces = [face for group in choices for face in group]
    overlaps = {face: set() for face in faces}
    for first, second in combinations(faces, 2):
        if not disjoint_interiors(first, second):
            overlaps[first].add(second)
            overlaps[second].add(first)

    def select(index, chosen):
        if index == len(choices):
            yield frozenset(chosen)
            return
        for face in choices[index]:
            if overlaps[face].isdisjoint(chosen):
                chosen.add(face)
                yield from select(index + 1, chosen)
                chosen.remove(face)

    yield from select(0, set())


def analyze(faces, bottom, top):
    """Check coverage and incidence, count degrees and construct geometric flips."""
    areas = [orient(*face) for face in faces]
    if min(areas) <= 0 or sum(areas) != len(bottom) + len(top) - 2:
        raise ValueError("incorrect covered area")
    incident = defaultdict(list)
    for face in faces:
        for edge in directed_edges(face):
            incident[tuple(sorted(edge))].append(face)
    boundary = {tuple(sorted(edge)) for rail in (bottom, top) for edge in zip(rail, rail[1:])}
    boundary.update((tuple(sorted((bottom[0], top[0]))), tuple(sorted((bottom[-1], top[-1])))))
    if {edge for edge, pair in incident.items() if len(pair) == 1} != boundary:
        raise ValueError("incorrect boundary")

    degree = Counter(p for edge in incident for p in edge)
    if set(degree) != set(bottom + top):
        raise ValueError("unused vertex")

    neighbors = set()
    for (p, q), adjacent in incident.items():
        if len(adjacent) == 1:
            continue
        if len(adjacent) != 2:
            raise ValueError("incorrect interior incidence")
        first, second = adjacent
        r, = set(first) - {p, q}
        s, = set(second) - {p, q}
        # The two diagonals have a proper crossing exactly in a strict convex quad.
        if (orient(p, q, r) * orient(p, q, s) < 0 and
                orient(r, s, p) * orient(r, s, q) < 0):
            neighbors.add((faces - {first, second}) | {triangle(r, s, p), triangle(r, s, q)})
    return tuple(degree[p] for p in bottom), tuple(degree[p] for p in top), neighbors


def decode(faces):
    # At y=1/2 each face spans an interval. Its midpoint times four is the
    # sum of the x coordinates of the two base vertices and twice the apex x.
    sections = []
    for face in faces:
        bottom = [x for x, y in face if y == 0]
        top = [x for x, y in face if y == 1]
        if len(bottom) == 2:
            sections.append((sum(bottom) + 2 * top[0], "B"))
        else:
            sections.append((sum(top) + 2 * bottom[0], "T"))
    if len({center for center, _ in sections}) != len(sections):
        raise ValueError("coincident section centers")
    return "".join(letter for _, letter in sorted(sections))


def generate(m, n):
    if min(m, n) < 1:
        raise ValueError("each rail needs at least one unit edge")
    bottom = [(i, 0) for i in range(m + 1)]
    top = [(j, 1) for j in range(n + 1)]
    graph = {faces: analyze(faces, bottom, top) for faces in tilings(bottom, top)}
    names = {faces: decode(faces) for faces in graph}
    if len(set(names.values())) != len(graph):
        raise ValueError("word does not identify the tiling")

    result = {}
    for faces, (bdeg, tdeg, neighbors) in graph.items():
        if any(neighbor not in graph or faces not in graph[neighbor][2] for neighbor in neighbors):
            raise ValueError("asymmetric or missing flipped tiling")
        result[names[faces]] = bdeg, tdeg, tuple(sorted(names[other] for other in neighbors))
    return dict(sorted(result.items()))
