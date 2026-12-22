"""Rebuild the finite tables from the supplied strip graphs and coordinate catalogs."""
import argparse
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def run(output):
    output = output.resolve()
    if output.is_relative_to(HERE.parent) or output.exists():
        raise ValueError("choose a new output directory outside this distribution")
    level = sys.flags.optimize
    if level not in (0, 1):
        raise ValueError("choose normal mode or optimization level 1")
    flag = "-OB" if level else "-B"
    env = dict(os.environ, PYTHONOPTIMIZE=str(level), PYTHONDONTWRITEBYTECODE="1")
    output.mkdir()
    for family, entry in (("legacy", "rebuild.py"), ("rank", "check.py")):
        subprocess.run([sys.executable, flag, HERE / family / entry, output / family],
                       cwd=HERE, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory outside this distribution")
    try:
        run(parser.parse_args().output)
    except subprocess.CalledProcessError:
        sys.exit("finite replay failed")
    except (OSError, ValueError) as error:
        sys.exit(str(error))
