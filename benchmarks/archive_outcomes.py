"""Archive an existing result losslessly; this never reruns an experiment."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path


def archive(directory):
    directory = Path(directory)
    source = directory / "outcomes.jsonl"
    target = directory / "outcomes.jsonl.gz"
    original = source.read_bytes()
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buffer,
                       compresslevel=9, mtime=0) as stream:
        stream.write(original)
    compressed = buffer.getvalue()
    if target.exists() and target.read_bytes() != compressed:
        raise FileExistsError("Existing archive differs; preserve its attempt history")
    if gzip.decompress(compressed) != original:
        raise RuntimeError("Lossless archive verification failed")
    target.write_bytes(compressed)
    receipt = {
        "action": "Lossless archival compression of an existing result; no experiment rerun",
        "source": source.name,
        "archive": target.name,
        "source_bytes": len(original),
        "archive_bytes": len(compressed),
        "records": len(original.splitlines()),
        "source_sha256": hashlib.sha256(original).hexdigest(),
        "archive_sha256": hashlib.sha256(compressed).hexdigest(),
        "decompressed_sha256": hashlib.sha256(gzip.decompress(target.read_bytes())).hexdigest(),
        "gzip_mtime": 0,
        "original_retained_locally": True,
    }
    (directory / "archive.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", help="Existing benchmark attempt directory")
    print(json.dumps(archive(parser.parse_args().directory), indent=2))
