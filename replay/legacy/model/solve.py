"""Decide a prescribed arrival order and emit a coordinate triangulation."""

import json
import sys


def read_query(raw):
    # For a valid row, its length alone requires more input bytes than m or n.
    # Larger integer literals can be saturated without losing a degree test.
    limit = len(raw) + 2
    digits = len(str(limit))

    def bounded_integer(token):
        if token.startswith("-"):
            return -1
        return limit if len(token) > digits else min(int(token), limit)

    def unique_fields(pairs):
        result = dict(pairs)
        if len(pairs) != len(result):
            raise ValueError("duplicate field")
        return result

    query = json.loads(raw.decode("utf-8"), parse_int=bounded_integer,
                       object_pairs_hook=unique_fields)
    if type(query) is not dict or query.keys() != {"m", "n", "bottom", "top", "order"}:
        raise ValueError("expected m, n, bottom, top and order")

    order = query["order"]
    if type(order) is not list or any(type(label) is not str for label in order):
        raise ValueError("order must be an array of labels")
    ranks = {label: k for k, label in enumerate(order)}
    positions = []
    targets = 0
    for dimension, row, letter in (("m", "bottom", "B"), ("n", "top", "T")):
        length, capacity = query[dimension], query[row]
        if type(length) is not int or length < 1:
            raise ValueError(f"{dimension} must be a positive integer")
        if type(capacity) is not list or len(capacity) != length + 1:
            raise ValueError(f"incorrect {row} array length")
        if any(type(c) is not int or c < 1 for c in capacity):
            raise ValueError(f"{row} capacities must be positive integers")

        rank = [None] * (length + 1)
        previous = -1
        for i in range(1, length):
            if capacity[i] == 1:
                k = ranks.get(f"{letter}{i}", -1)
                if k <= previous:
                    raise ValueError(f"missing or out-of-order {letter}{i}")
                rank[i] = previous = k
                targets += 1
        positions.append(rank)
    if targets != len(order):
        raise ValueError("unexpected or repeated order label")
    return query["bottom"], query["top"], *positions


def prefix_counts(rank):
    counts = []
    total = 0
    for k in rank:
        total += k is not None
        counts.append(total)
    return counts


def solve(bottom, top, bottom_rank, top_rank):
    m, n = len(bottom) - 1, len(top) - 1
    b_count, t_count = prefix_counts(bottom_rank), prefix_counts(top_rank)
    # Bits record direction changes on the selected path into each state.
    switch = [bytearray(n + 1) for _ in range(m + 1)]
    b_run, t_run = [0] * (n + 1), [0] * (n + 1)
    for i in range(m + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            consumed = b_count[i] + t_count[j]
            new_b = new_t = 0  # zero means unreachable
            if i and (bottom_rank[i] is None or bottom_rank[i] == consumed - 1):
                # At this column the vectors still refer to row i-1.
                if t_run[j] or (i, j) == (1, 0):
                    new_b = 1
                    switch[i][j] |= 1
                elif 0 < b_run[j] < top[j]:
                    new_b = b_run[j] + 1
            if j and (top_rank[j] is None or top_rank[j] == consumed - 1):
                # The column immediately to the left is already on row i.
                if b_run[j - 1] or (i, j) == (0, 1):
                    new_t = 1
                    switch[i][j] |= 2
                elif 0 < t_run[j - 1] < bottom[i]:
                    new_t = t_run[j - 1] + 1
            b_run[j], t_run[j] = new_b, new_t

    if not (b_run[n] or t_run[n]):
        return {"feasible": False, "triangles": None}
    i, j = m, n
    last_b = bool(b_run[n])
    faces = []
    while i or j:
        change = switch[i][j]
        if last_b:
            faces.append(((i - 1, 0), (i, 0), (j, 1)))
            last_b = not (change & 1)
            i -= 1
        else:
            faces.append(((i, 0), (j - 1, 1), (j, 1)))
            last_b = bool(change & 2)
            j -= 1
    faces.reverse()
    return {"feasible": True, "triangles": faces}


def main():
    invalid = False
    for line, raw in enumerate(sys.stdin.buffer, 1):
        try:
            query = read_query(raw)
        except (ValueError, RecursionError) as exc:
            result = {"error": "invalid_input", "line": line, "message": str(exc)}
            invalid = True
        else:
            result = solve(*query)
        print(json.dumps(result, separators=(",", ":")), flush=True)
    return 2 if invalid else 0


if __name__ == "__main__":
    sys.exit(main())
