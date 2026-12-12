"""Partition generated kernel reductions into independently replayable Lean modules."""
from pathlib import Path

folder = Path(__file__).resolve().parents[1] / "C94"
# Split only at declaration boundaries. Every original declaration is emitted once.
starts = {
    0: [0, 2, 4, 6, 8],
    1: [0, 2, 4, 6, 8],
    2: [0, 2, 4, 6, 8],
    3: [0, 2, 4, 6, 8, 10],
    4: [0, 2, 4, 6, 8, 9, 10],
}
for i, cuts in starts.items():
    target = folder / f"CertG2Check{i}.lean"
    source = target.read_text()
    head, body = source.split("set_option Elab.async false\n", 1)
    head = head.split("/-!", 1)[0] + "@[expose] public section\nnamespace C94.Cert\n\nset_option maxRecDepth 200000\nset_option Elab.async false\n\n"
    body = body.rsplit("end C94.Cert", 1)[0]
    end = "\nend C94.Cert\n"
    start = [body.index(f"theorem s{i}_{c}_0_ok ") for c in cuts]
    split = body.index("def r2999TailU ") if i == 4 else len(body)
    data, proof = body[:start[0]], body[start[0]:split]
    data_name = f"CertG2Data{i}"
    if i == 4:
        last = body.index("theorem r2999_u_h0 ")
        data += body[split:last]
    (folder / (data_name + ".lean")).write_text(head + data + end)
    imports = []
    part_head = head.replace("C94.PricingExec", "C94." + data_name)
    def emit(name, text):
        (folder / (name + ".lean")).write_text(part_head + text + end)
        imports.append("public import C94." + name)
    pieces = [body[a:b] for a,b in zip(start, start[1:] + [split])]
    assert "".join(pieces) == proof
    for j, chunk in enumerate(pieces):
        emit(f"CertG2Part{i}_{j}", chunk)
    join = ""
    if i == 4:
        tail = [last] + [body.index("def r2999FiltU" + str(j) + " ") for j in [1,3,4]]
        tail += [body.index("theorem r2999_u_h5 "),body.index("theorem r2999_u_h9 "),body.index("def r2999FiltG0 ")]
        for j,(a,b) in enumerate(zip(tail,tail[1:])):
            emit(f"CertG2Last{j}", body[a:b])
        join = body[tail[-1]:]
    target.write_text(head.replace("public import C94.PricingExec", "\n".join(imports)) + join + end)
    print(i, "parts", len(imports))
