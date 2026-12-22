"""Solve or verify one strip query per physical UTF-8 line."""
import argparse
import json
import sys

from solve import solve
from checker import check


class IntegerToken(str):
    """Exact spelling of an unquoted JSON integer."""


def invalid(*_):
    raise ValueError("invalid request")


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        invalid()
    return obj


def bounded(digits, limit):
    """Cap a canonical unsigned JSON integer before decimal conversion."""
    bound = str(limit)
    if (len(digits), digits) >= (len(bound), bound):
        return limit
    return int(digits)


def read_row(tokens, limit, prefix, ranks):
    capacities = []
    positions = [None] * len(tokens)
    previous = -1
    targets = 0
    for i, token in enumerate(tokens):
        if type(token) is not IntegerToken or token[0] not in "123456789":
            invalid()
        capacities.append(bounded(token, limit))
        if 0 < i < len(tokens) - 1 and token == "1":
            rank = ranks.get(f"{prefix}{i}", -1)
            if rank <= previous:
                invalid()
            positions[i] = previous = rank
            targets += 1
    return capacities, positions, targets


def read_faces(faces, max_x):
    if type(faces) is not list:
        invalid()
    result = []
    for face in faces:
        if type(face) is not list or len(face) != 3:
            invalid()
        points = []
        for point in face:
            if type(point) is not list or len(point) != 2:
                invalid()
            coords = []
            for token, upper in zip(point, (max_x, 1)):
                if type(token) is not IntegerToken:
                    invalid()
                # Preserve out-of-board status even for enormous integers.
                if token[0] == "-":
                    coords.append(0 if token == "-0" else -1)
                else:
                    coords.append(bounded(token, upper + 1))
            points.append(tuple(coords))
        result.append(points)
    return result


def read_request(raw, mode):
    obj = json.loads(raw.decode("utf-8"), parse_int=IntegerToken,
                     parse_float=invalid, parse_constant=invalid,
                     object_pairs_hook=unique_fields)
    keys = {"bottom", "top", "order"}
    if mode == "check":
        keys.add("faces")
    if type(obj) is not dict or obj.keys() != keys:
        invalid()
    bottom, top, order = obj["bottom"], obj["top"], obj["order"]
    if any(type(row) is not list or len(row) < 2 for row in (bottom, top)):
        invalid()
    if type(order) is not list or any(type(label) is not str for label in order):
        invalid()

    m, n = len(bottom) - 1, len(top) - 1
    ranks = {label: i for i, label in enumerate(order)}
    bottom, bottom_rank, b_count = read_row(bottom, max(2, n), "B", ranks)
    top, top_rank, t_count = read_row(top, max(2, m), "T", ranks)
    if b_count + t_count != len(order):
        invalid()

    faces = read_faces(obj["faces"], max(m, n)) if mode == "check" else None
    return bottom, top, bottom_rank, top_rank, order, faces


def answer(raw, mode):
    try:
        bottom, top, bottom_rank, top_rank, order, faces = read_request(raw, mode)
    except (ValueError, RecursionError):
        return {"status": "invalid"}

    if mode == "check":
        return {"status": "yes" if check(bottom, top, order, faces) else "rejected"}

    result = solve(bottom, top, bottom_rank, top_rank)
    if result["feasible"]:
        return {"status": "yes", "faces": result["triangles"]}
    return {"status": "no"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("solve", "check"))
    mode = parser.parse_args().mode
    for line, raw in enumerate(sys.stdin.buffer, 1):
        result = answer(raw, mode)
        print(json.dumps({"line": line, **result}, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
