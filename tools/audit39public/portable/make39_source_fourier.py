"""Specialize the ten explicit witnesses in the pinned Goldbach Fourier proofs."""

from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "goldbach-two-sol-1130/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean"
LAB = ROOT / "tools/QuantRowsToJoint39ExplicitFourier.lean"
OUT = Path(__file__).with_name("Chen39SourceFourier.lean")
SMALL = "ρ / 8388608 / 4"
BOX = "min (η / 2097152) (α / 16)"
RESIDUAL = "min (arcExponent q / 2097152) (rankAlpha q / 16)"


def specialize(text, start, namespace, name, witness, variable, local_names, edits):
    """Keep the original proof after replacing its existential head by the chosen value."""
    first = start - 1
    assert text[first].startswith("theorem " + name + " ")
    end = first + 1
    while end < len(text) and not re.match(
        r"^(theorem |private theorem |lemma |def |noncomputable def |end |namespace |/-!|set_option )", text[end]
    ):
        end += 1
    body = "\n".join(text[first:end]).rstrip()
    assert f"∃ {variable} : ℝ," in body
    body = body.replace(f"∃ {variable} : ℝ,", f"let {variable} : ℝ := {witness}; ", 1)
    body = body.replace("theorem " + name + " ", "theorem " + name + "_explicit39 ", 1)
    for old, new in edits:
        if body.count(old) != 1:
            raise ValueError(f"{name}: expected one occurrence of {old!r}")
        body = body.replace(old, new)
    body = body.replace("if_pos ", "ite_eq_left ").replace("if_neg ", "ite_eq_right ")
    if name in ("remove_presieved_logprime", "remove_presieved_switch"):
        body = body.replace("by dsimp only [σ]; linarith only [hρ])", "by linarith only [hρ])")
    if name == "remove_presieved_switch":
        body = body.replace("(by linarith only [hσ]))", "(by change 1 - σ / 2 ≤ 1 - σ / 4; linarith only [hσ]))")
    if name == "block_fourier":
        body = body.replace("    change (_-averaged B z w y b q a s r n)+(averaged B z w y b q a s r n-_)=_\n", "")
    ns_line = first
    while not text[ns_line].startswith("namespace "):
        ns_line -= 1
    openings = [line for line in text[ns_line + 1:first] if line.startswith("open ")]
    visible = {namespace}
    for line in openings:
        visible.update(word.split(".")[-1] for word in line.split()[1:])
    candidates = {}
    for fqname, shortname in local_names:
        if fqname.split(".")[-2] in visible and re.search(
            r"(?<![\w.'])" + re.escape(shortname) + r"(?![\w'])", body
        ):
            if shortname not in candidates or fqname.split(".")[-2] == namespace:
                candidates[shortname] = fqname
    private_names = list(candidates.values())
    for shortname, fqname in candidates.items():
        body = re.sub(r"(?<![\w.'])" + re.escape(shortname) + r"(?![\w'])", fqname, body)
    opened_private = ""
    if private_names:
        opened_private = ("open private " + "\n  ".join(dict.fromkeys(private_names))
                          + " from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d\n")
    return (f"namespace ChenSquareSample.{namespace}\n\n" + "\n".join(dict.fromkeys(openings))
            + "\nopen scoped Classical Topology\n" + opened_private
            + "\nset_option maxHeartbeats 4000000 in\n" + body
            + f"\n\nend ChenSquareSample.{namespace}\n")


def collect_privates(text):
    found = []
    current = ""
    for line in text:
        if (m := re.match(r"^namespace ([\w.]+)", line)):
            current = m.group(1).split(".")[-1]
        elif (m := re.match(r"^(?:noncomputable )?private (?:noncomputable )?(?:theorem|lemma|def|abbrev) ([\w']+)", line)):
            name = m.group(1)
            found.append((f"ChenSquareSample.{current}.{name}", name))
    return found


def inherited(call, witness, variable, field_names):
    original = "obtain ⟨" + variable + "," + field_names + "⟩ := " + call
    after = ("let " + variable + " : ℝ := " + witness + "\n  obtain ⟨" + field_names
             + "⟩ := " + call.split()[0] + "_explicit39 " + " ".join(call.split()[1:]))
    return original, after


def main():
    text = SOURCE.read_text(encoding="utf-8-sig").splitlines()
    privates = collect_privates(text)
    specs = [
        (27728, "SieveFourier", "remove_presieved_logprime", SMALL, "κ",
         [("refine ⟨σ/4,by positivity,by dsimp only [σ]; linarith", "refine ⟨by positivity,by linarith")]),
        (27864, "ChenSieve", "remove_presieved_rosser", SMALL, "κ",
         [inherited("remove_presieved_logprime hρ hρ'", SMALL, "κ", "hκ,hκ₁,hh"),
          ("refine ⟨κ,hκ,hκ₁", "refine ⟨hκ,hκ₁")]),
        (28215, "SieveFourier", "remove_presieved_switch", SMALL, "κ",
         [("refine ⟨σ/4,by positivity,by dsimp only [σ]; linarith", "refine ⟨by positivity,by linarith")]),
        (28377, "ChenSieve", "remove_switched_rosser", SMALL, "κ",
         [inherited("remove_presieved_switch hρ hρ'", SMALL, "κ", "hκ,hκ₁,hh"),
          ("refine ⟨κ,hκ,hκ₁", "refine ⟨hκ,hκ₁")]),
        (33988, "WindowModel", "two_box_residual", BOX, "κ",
         [("refine ⟨κ,hk,by linarith", "refine ⟨hk,by linarith")]),
        (34889, "ChenMinor", "prime_row_fourier", SMALL, "κ",
         [inherited("remove_presieved_rosser k hρ hρ'", SMALL, "κ", "hκ,hκ₁,hrem"),
          ("refine ⟨κ,hκ,hκ₁", "refine ⟨hκ,hκ₁")]),
        (34910, "ChenMinor", "switch_row_fourier", SMALL, "κ",
         [inherited("remove_switched_rosser k hρ hρ'", SMALL, "κ", "hκ,hκ₁,hrem"),
          ("refine ⟨κ,hκ,hκ₁", "refine ⟨hκ,hκ₁")]),
        (35615, "ChenMinor", "residual_boxes", BOX, "κ",
         [inherited("two_box_residual hη hη' hα hα'", BOX, "κ", "hκ,hκ₁,hh"),
          ("refine ⟨κ,hκ,hκ₁", "refine ⟨hκ,hκ₁")]),
        (36367, "ChenMinor", "fourier_rows", f"min κ (min ({SMALL}) ({SMALL}))", "k",
         [inherited("prime_row_fourier (q^3) hρ hρ'", SMALL, "p₀", "hp₀,hp₁,hprime"),
          inherited("switch_row_fourier (q^3) hρ hρ'", SMALL, "s₀", "hs₀,hs₁,hswitch"),
          ("refine ⟨k,hk,hkκ.trans_lt", "refine ⟨hk,hkκ.trans_lt")]),
        (36588, "ChenMinor", "block_fourier", f"(min k ({RESIDUAL})) / 4", "h",
         [inherited("residual_boxes hg hg' hα ha", RESIDUAL, "v", "hv,hv',hh"),
          ("refine ⟨k₀/4,by positivity", "refine ⟨by positivity")]),
    ]
    parts = ["import QuantRowsToJoint39Auxiliary\n\n/-! Explicit witness versions of ten Goldbach project "
             "proofs, adapted from Apache-2.0 source revision de423746b17cfa099340988b7f9f45a04039cdf6. "
             "Each statement uses the exponent provided by the original mathematical proof. -/\n"]
    for start, ns, name, witness, var, edits in specs:
        parts.append(specialize(text, start, ns, name, witness, var, privates, edits))
    lab = LAB.read_text(encoding="utf-8-sig")
    header = lab[lab.index("open Finset Filter ChenSquareSample"):lab.index("private def witnessSources")]
    last = lab[lab.index("noncomputable def canonicalU"):].replace(
        "end QuantRowsToJoint39ExplicitFourier", "end Chen39SourceFourier"
    )
    for old, new in (("source_fourier_rows", "fourier_rows_explicit39"),
                     ("source_block_fourier", "block_fourier_explicit39")):
        last = last.replace(old, new)
    parts.append("namespace Chen39SourceFourier\n\n" + header + last)
    OUT.write_text("\n".join(parts), encoding="utf-8")


if __name__ == "__main__":
    main()
