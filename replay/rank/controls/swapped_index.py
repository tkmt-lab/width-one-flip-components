"""Negative control that swaps the two lowest ranks in just one group."""

import json

import small_index


def _swap(bottom, top, order, r):
    if tuple(bottom) == (2, 2, 2) and tuple(top) == (2, 2, 2) and not order:
        if r in (0, 1):
            return 1 - r
    return r


def rank(bottom, top, order, triangles):
    r = small_index.rank(bottom, top, order, triangles)
    return _swap(bottom, top, order, r)


def unrank(bottom, top, order, r):
    return small_index.unrank(bottom, top, order, _swap(bottom, top, order, r))


def demo():
    bottom, top, order = [2, 2, 2], [2, 2, 2], []
    for i in (0, 1):
        expected_faces = small_index.unrank(bottom, top, order, i)
        actual_rank = rank(bottom, top, order, expected_faces)
        actual_faces = unrank(bottom, top, order, i)
        roundtrip_rank = rank(bottom, top, order, actual_faces)
        roundtrip_faces = unrank(bottom, top, order, actual_rank)
        print(json.dumps({
            "bottom": bottom, "top": top, "order": order,
            "expected_rank": i, "actual_rank": actual_rank,
            "expected_triangles": expected_faces, "actual_triangles": actual_faces,
            "rank_of_unrank": roundtrip_rank,
            "unrank_of_rank_matches_input": roundtrip_faces == expected_faces,
        }))
        if (actual_rank == i or actual_faces == expected_faces
                or roundtrip_rank != i or roundtrip_faces != expected_faces):
            raise AssertionError("the transposition did not give the expected controls")


if __name__ == "__main__":
    demo()
