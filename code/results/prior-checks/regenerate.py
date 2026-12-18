import os, subprocess, tempfile
from pathlib import Path

with tempfile.TemporaryDirectory() as folder:
    base = Path(__file__).resolve().parent
    out = Path(folder)
    env = dict(os.environ)
    env.pop("MATRIX", None)
    for name in ["minimum", "directions"]:
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                str(base / (name + ".cpp")),
                "-o",
                str(out / name),
            ],
            check=True,
        )
    for e, f, t in [(4, 5, 2), (2, 5, 2), (3, 4, 3)]:
        for m in [143, 151, 171, 179, 205, 213, 233, 241]:
            s = subprocess.check_output(
                [str(out / "minimum"), *map(str, (e, f, t, m))], text=True, env=env
            )
            if "NO: boundary eliminated" not in s:
                raise RuntimeError(s)
            print(e, f, t, m, "boundary eliminated")
    import gzip

    matrix = out / "matrix"
    subprocess.run(
        [str(out / "directions"), "2", "5", "2", "0", "6"],
        check=True,
        env=dict(env, MATRIX=str(matrix)),
    )
    ref = base.parents[2] / "certificates/prior-checks/catalogue.gz"
    if matrix.read_bytes().split() != gzip.decompress(ref.read_bytes()).split():
        raise RuntimeError("Catalogue mismatch")
    print("Catalogue regenerated")
