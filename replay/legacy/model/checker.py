"""Verify a submitted triangulation directly from its vertex coordinates."""


def check(bottom, top, order, faces):
    """Return whether the faces triangulate the strip with the given bounds and order."""
    capacities = (bottom, top)
    last = (len(bottom) - 1, len(top) - 1)
    if min(last) < 1 or len(faces) != sum(last):
        return False

    neighbors = {}
    base_edges = set()
    from_left_edge = {}
    right_edges = set()
    for face in faces:
        rows = ([], [])
        points = []
        for x, y in face:
            if y not in (0, 1) or not 0 <= x <= last[y]:
                return False
            point = (x, y)
            rows[y].append(point)
            points.append(point)

        if len(rows[0]) == 2 and len(rows[1]) == 1:
            base_row = 0
        elif len(rows[1]) == 2 and len(rows[0]) == 1:
            base_row = 1
        else:
            return False
        left, right = sorted(rows[base_row])
        apex = rows[1 - base_row][0]
        if right[0] != left[0] + 1 or (left, right) in base_edges:
            return False
        base_edges.add((left, right))

        # Canonicalize each cross-row edge as its bottom and top endpoint.
        if base_row == 0:
            left_edge, right_edge = (left, apex), (right, apex)
        else:
            left_edge, right_edge = (apex, left), (apex, right)
        if left_edge in from_left_edge or right_edge in right_edges:
            return False
        from_left_edge[left_edge] = (right_edge, right)
        right_edges.add(right_edge)

        a, b, c = points
        neighbors.setdefault(a, set()).update((b, c))
        neighbors.setdefault(b, set()).update((a, c))
        neighbors.setdefault(c, set()).update((a, b))

    for y, row in enumerate(capacities):
        for x, capacity in enumerate(row):
            incident = neighbors.get((x, y))
            base_degree = 2 if x in (0, last[y]) else 3
            if incident is None or len(incident) > base_degree + capacity:
                return False

    # At every interior height each face spans a positive-width interval.
    # Exact shared edges make these intervals meet from side to side.
    edge = ((0, 0), (0, 1))
    end = ((last[0], 0), (last[1], 1))
    arrival_order = []
    while edge in from_left_edge:
        edge, (x, y) = from_left_edge.pop(edge)
        if 0 < x < last[y] and capacities[y][x] == 1:
            arrival_order.append(("B", "T")[y] + str(x))
    return edge == end and not from_left_edge and arrival_order == order
