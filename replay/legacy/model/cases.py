"""Contract-labelled raw JSONL controls. Only the fixtures define their expected replies."""

import json
import sys


def compact(value):
    return json.dumps(value, separators=(",", ":")).encode("ascii")


B0, B1, B2 = (0, 0), (1, 0), (2, 0)
T0, T1, T2 = (0, 1), (1, 1), (2, 1)
SQUARE = ((T0, B0, B1), (T0, B1, T1))
SQUARE_FLIP = ((T0, B0, T1), (T1, B0, B1))
ZIGZAG = (*SQUARE, (T1, B1, B2), (T1, B2, T2))
FAN = ((T0, B0, B1), (T0, B1, B2), (T0, B2, T1))


def members(mode, bottom=b"[1,1]", top=b"[1,1]", order=b"[]", faces=None):
    fields = [(b'"bottom"', bottom), (b'"top"', top), (b'"order"', order)]
    if mode == "check":
        fields.append((b'"faces"', compact(SQUARE) if faces is None else faces))
    return fields


def obj(fields):
    return b"{" + b",".join(key + b":" + value for key, value in fields) + b"}"


def query(mode, **fields):
    return obj(members(mode, **fields))


def invalid_cases(mode):
    fields = members(mode)
    for i, (key, value) in enumerate(fields):
        name = key[1:-1].decode("ascii")
        yield "missing-" + name, obj(fields[:i] + fields[i + 1:])
        yield "duplicate-" + name, obj(fields + [(key, value)])
        # Escape the first letter in the *raw* duplicate key.
        alias = b'"\\u' + ("%04x" % key[1]).encode("ascii") + key[2:]
        yield "escaped-duplicate-" + name, obj(fields + [(alias, value)])
    yield "extra-minimal", obj(fields + [(b'"extra"', b"0")])
    yield "extra-m", obj(fields + [(b'"m"', b"1")])
    if mode == "solve":
        yield "faces-in-solve", query("check")

    d = sys.int_info.default_max_str_digits
    bad_tokens = {
        "zero": b"0", "negative-zero": b"-0", "negative": b"-1",
        "leading-zero": b"01", "quoted": b'"1"', "true": b"true",
        "false": b"false", "null": b"null", "fraction": b"1.0",
        "exponent": b"1e+0", "plus-sign": b"+2", "nan": b"NaN",
        "non-ascii-digit": "\u0661".encode(), "suffix": b"9" * (4 * d + 1) + b"x",
        "long-fraction": b"9" * (d + 1) + b".0",
    }
    for name, value in bad_tokens.items():
        yield "capacity-" + name, query(mode, bottom=b"[" + value + b",1]")
    for name, overrides in (
        ("bottom-scalar", {"bottom": b"1"}),
        ("bottom-short", {"bottom": b"[1]"}),
        ("top-empty", {"top": b"[]"}),
        ("order-not-array", {"order": b'"B1"'}),
        ("order-endpoint", {"order": b'["T1"]'}),
        ("order-unmarked", {"bottom": b"[2,2,2]", "order": b'["B1"]'}),
        ("order-missing", {"bottom": b"[1,1,1]"}),
        ("order-duplicate", {"bottom": b"[1,1,1]", "order": b'["B1","B1"]'}),
        ("order-padded", {"top": b"[1,1,1]", "order": b'["T01"]'}),
        ("order-wrong-case", {"top": b"[1,1,1]", "order": b'["t1"]'}),
        ("order-number", {"bottom": b"[1,1,1]", "order": b"[1]"}),
        ("order-backward", {"top": b"[1,1,1,1]", "order": b'["T2","T1"]'}),
    ):
        yield name, query(mode, **overrides)
    for name, raw in (
        ("blank", b""), ("only-whitespace", b"\r\t "), ("broken-json", b"{"),
        ("invalid-utf8", obj(fields + [(b'"\xff"', b'0')])),
        ("utf8-in-value", query(mode, order=b'["\xff"]')),
        ("two-objects", obj(fields) + obj(fields)), ("array-root", b"[]"),
        ("cr-between-objects", obj(fields) + b"\r" + obj(fields)),
        ("stray-utf8-byte", obj(fields) + b"\xff"),
        ("unicode-line-separator", obj(fields + [(b'"\xe2\x80\xa8"', b'0')])),
    ):
        yield name, raw
    if mode == "check":
        for name, faces in (
            ("not-array", b"null"), ("face-not-array", b"[true]"),
            ("face-short", b"[[[0,0],[1,0]]]"),
            ("face-long", b"[[[0,0],[1,0],[1,1],[0,1]]]"),
            ("point-not-array", b"[[[0,0],[1,0],0]]"),
            ("point-short", b"[[[0,0],[1,0],[1]]]"),
            ("point-long", b"[[[0,0],[1,0],[1,1,1]]]"),
            ("boolean", b"[[[0,0],[1,0],[true,1]]]"),
            ("quoted", b'[[[0,0],[1,0],["1",1]]]'),
            ("decimal", b"[[[0,0],[1,0],[1.0,1]]]"),
            ("exponent", b"[[[0,0],[1,0],[1e0,1]]]"),
        ):
            yield "faces-" + name, query(mode, faces=faces)


def geometry_cases(mode):
    both = {"bottom": b"[1,1,1]", "top": b"[1,1,1]"}
    forward, backward = b'["B1","T1"]', b'["T1","B1"]'
    if mode == "solve":
        yield "forward-order", query(mode, **both, order=forward), "yes"
        yield "reverse-order", query(mode, **both, order=backward), "yes"
    else:
        fixed = dict(both, faces=compact(ZIGZAG))
        yield "forward-order", query(mode, **fixed, order=forward), "yes"
        yield "reverse-fixed-witness", query(mode, **fixed, order=backward), "rejected"
        yield "permuted-faces", query(mode, **both, order=forward,
                                      faces=compact(ZIGZAG[::-1])), "yes"
        yield "permuted-points", query(mode, **both, order=forward,
                                       faces=compact([f[::-1] for f in ZIGZAG])), "yes"
        fan = {"bottom": b"[1,2,1]", "faces": compact(FAN)}
        yield "endpoint-at-limit", query(mode, **fan, top=b"[2,1]"), "yes"
        yield "endpoint-over-limit", query(mode, **fan, top=b"[1,1]"), "rejected"
        yield "second-diagonal", query(mode, faces=compact(SQUARE_FLIP)), "yes"
        for name, faces in (
            ("missing-face", SQUARE[:1]), ("duplicate-face", [SQUARE[0]] * 2),
            ("cross-and-hole", [SQUARE[0], SQUARE_FLIP[0]]), ("empty-faces", []),
            ("repeated-point", [SQUARE[0], (T0, T0, T1)]),
            ("outside", [SQUARE[0], (T1, B1, (1, 2))]),
        ):
            yield name, query(mode, faces=compact(faces)), "rejected"
        signed = compact(SQUARE).replace(b"0", b"-0")
        yield "coordinate-negative-zero", query(mode, faces=signed), "yes"
        huge = b"9" * (sys.int_info.default_max_str_digits + 1)
        for name, x in (("huge-coordinate", huge), ("huge-negative-coordinate", b"-" + huge)):
            yield name, query(mode, faces=compact(SQUARE).replace(b"0", x, 1)), "rejected"

    assorted = obj(reversed(members(mode))).replace(b'"order"', br'"ord\u0065r"')
    yield "escaped-key-reordered", b"\t " + assorted + b" \r", "yes"
    escaped = br'["\u00421","T1"]'
    yield "escaped-label", query(mode, **both, order=escaped, faces=compact(ZIGZAG)), "yes"


def digit_cases(mode):
    d = sys.int_info.default_max_str_digits
    for size in (d - 1, d, d + 1, 4 * d + 1):
        token = b"9" * size
        minimal = b"[" + token + b",1]"
        # Both square diagonals fit. Spaces before/after the closing brace exercise splicing.
        good = obj(reversed(members(mode, bottom=minimal)))
        good = b" \t" + good[:-1] + b" \t} \r"
        yield f"{size}-square", good, "yes"
        if mode == "solve":
            # Three bottom edges require upper apices. Each of the two can take only one.
            impossible = b"[" + token + b",2,2,2]"
            yield f"{size}-impossible", query(mode, bottom=impossible), "no"
        else:
            yield f"{size}-wrong-faces", query(mode, bottom=minimal,
                                               faces=compact([SQUARE[0]] * 2)), "rejected"


def batch(name, entries, final_lf):
    rows = list(entries)
    wire = b"\n".join(raw for _, raw, _ in rows)
    if final_lf:
        wire += b"\n"
    return name, wire, [(case, status) for case, _, status in rows]


def batches(mode):
    if mode not in ("solve", "check"):
        raise ValueError(mode)
    good = query(mode)
    mixed = [("before-errors", good, "yes")]
    for name, bad in invalid_cases(mode):
        mixed.extend(((name, bad, "invalid"), ("after-" + name, good, "yes")))
    yield batch("contract-and-recovery", mixed, final_lf=False)
    yield batch("geometry", geometry_cases(mode), final_lf=True)
    yield batch("decimal-limits", digit_cases(mode), final_lf=False)
    yield "empty-file", b"", []
    yield "single-empty-line", b"\n", [("blank-terminated", "invalid")]
    for final_lf in (False, True):
        yield batch(f"one-row-final-lf-{int(final_lf)}", [("one-good", good, "yes")], final_lf)
