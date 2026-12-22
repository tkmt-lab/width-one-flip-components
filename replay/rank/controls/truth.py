"""Read the frozen coordinate catalogs used as inputs to the finite rank comparisons."""
from functools import lru_cache
import gzip
import hashlib
import json
from math import comb
from pathlib import Path


BASE = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def distinct(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"repeated JSON key {key}")
        result[key] = value
    return result


def faces(value, m, n):
    require(isinstance(value, list) and len(value) == m + n, "wrong number of faces")
    result = []
    for face in value:
        require(len(face) == 3, "wrong number of vertices")
        tri = []
        for point in face:
            require(type(point) is list and len(point) == 2, "invalid point")
            x, y = point
            require(type(x) is int and type(y) is int and y in (0, 1)
                    and 0 <= x <= (m, n)[y], "point outside the board")
            tri.append((x, y))
        require(tri == sorted(set(tri)), "duplicate or unsorted vertices")
        result.append(tuple(tri))
    require(result == sorted(set(result)), "duplicate or unsorted faces")
    return tuple(result)


@lru_cache(maxsize=1)
def all_catalogs():
    raw = (BASE / "unrestricted.json").read_bytes()
    source = json.loads(raw, object_pairs_hook=distinct)
    require(set(source) == {"2x2", "2x3", "3x2", "3x3"}, "invalid shapes")
    catalogs = {}
    for key, entries in source.items():
        m, n = map(int, key.split("x"))
        catalog = tuple(faces(value, m, n) for value in entries)
        require(len(catalog) == len(set(catalog)) == comb(m+n, m), "invalid unrestricted catalog")
        catalogs[m, n] = catalog
    require(hashlib.sha256(raw).hexdigest() ==
            "3e439d78d4f2fe0a428603073918f68d672cb18c40d9262e3e451986cc9baea9",
            "unrestricted catalog SHA-256")
    return catalogs


def catalog_faces(m, n):
    return all_catalogs()[m, n]


@lru_cache(maxsize=1)
def read_groups():
    with gzip.open(BASE / "positions.jsonl.gz", "rb") as src:
        raw = src.read(469811)
    require(len(raw) == 469810, "coordinate catalog length")
    result, keys = [], set()
    for line in raw.splitlines():
        row = json.loads(line, object_pairs_hook=distinct)
        require(set(row) == {"bottom", "top", "order", "positions"}, "invalid group fields")
        bottom, top, order = (tuple(row[k]) for k in ("bottom", "top", "order"))
        m, n = len(bottom)-1, len(top)-1
        catalog = catalog_faces(m, n)
        require(all(type(x) is int and x in (1, 2) for x in bottom + top), "invalid capacity")
        for label, caps in (("B", bottom), ("T", top)):
            marked = [f"{label}{i}" for i in range(1, len(caps)-1) if caps[i] == 1]
            require([v for v in order if v.startswith(label)] == marked, "invalid arrival order")
        require(all(v.startswith(("B","T")) for v in order), "unregistered arrival label")
        key = (bottom, top, order)
        require(key not in keys, "repeated group")
        keys.add(key)
        items = []
        for i, pos in enumerate(row["positions"]):
            require(set(pos) == {"rank", "word", "triangles"}, "invalid position fields")
            require(type(pos["rank"]) is int and pos["rank"] == i, "invalid rank")
            word = pos["word"]
            require(len(word) == m+n and word.count("B") == m and word.count("T") == n,
                    "invalid word")
            obj = faces(pos["triangles"], m, n)
            require(obj in catalog, "unregistered face set")
            items.append((word, obj))
        words = [word for word, _ in items]
        require(words == sorted(set(words)) and len({obj for _, obj in items}) == len(items),
                "noncanonical positions")
        result.append((*key, tuple(items)))
    require(len(result) == 992, "group coverage")
    require(hashlib.sha256(raw).hexdigest() ==
            "caecb3a0feef6f061308bc8a2863a551d53a10cb58dfa016bbfb291f0d6e8af1",
            "coordinate catalog SHA-256")
    return tuple(result)


def groups():
    yield from read_groups()
