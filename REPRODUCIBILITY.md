# Reproducibility

How a stranger, on a fresh machine, can rebuild this repository and independently confirm every claim in [`CLAIMS.md`](CLAIMS.md).

## Pinned toolchain

- **Version under discussion:** tag `v2.2.1` (also `version: "2.2.1"` in `CITATION.cff`, released 2026-07-17).
- **Lean:** `leanprover/lean4:v4.31.0` (the exact contents of `lean-toolchain`; `elan` reads this file automatically).
- **Mathlib:** commit `94fba23a1390006d2c960739fec79a580e947d85`, pinned in `lake-manifest.json`. All transitive dependencies (Batteries, Aesop, Qq, ProofWidgets, and others) are pinned in the same manifest. The one direct non-Mathlib dependency is `checkdecls` (PatrickMassot/checkdecls), used only for the blueprint-correspondence check.

## Fresh-clone build

```sh
git clone https://github.com/SciSolv/weingarten-lean.git
cd weingarten-lean
git checkout v2.2.1
lake exe cache get   # fetch prebuilt Mathlib oleans (optional but strongly advised)
lake build
```

This repository has no private dependencies: a bare clone builds. A clean `lake build` is a complete kernel verification of every result in the development. If the Mathlib cache for the pinned commit has aged out, `lake build` compiles Mathlib from source — slow, but the result is identical.

## The CI gates

Workflow file: `.github/workflows/blueprint.yml`. Every push to `main` runs four checks, each of which fails the build on error:

1. **`lake build`** (via `leanprover/lean-action`) — kernel verification of all declarations.
2. **`lake env lean scripts/AxiomsAudit.lean`** — walks every `Weingarten`-rooted constant with `Lean.collectAxioms` and fails (nonzero exit) if any axiom outside `propext`, `Classical.choice`, `Quot.sound` appears; this soundly excludes `sorry` (`sorryAx`) and `native_decide` (`Lean.ofReduceBool` / `Lean.ofReduceNat`).
3. **`lake exe checkdecls blueprint/lean_decls`** — every declaration named by a blueprint `\lean{}` tag exists in the compiled environment.
4. **`python3 scripts/verify_all.py`** — the exact-arithmetic cross-check suites (Python standard library only, no floats): independent recomputation of the finite content of the computational theorems, exhaustive up to stated bounds (all of `S_n` for `n ≤ 5`, sum rules to `n ≤ 7`, all pairings for `2n ≤ 8`). Per-theorem ledger: `scripts/VERIFICATION.md`.

## Checking the axioms yourself

After `lake build`, from the repository root:

```sh
lake env lean scripts/AxiomsAudit.lean
```

Expected output on v2.2.1 (the constant count is the reproducible part; elapsed time varies by machine):

```
AxiomsAudit: PASS -- 1252 Weingarten constants audited; every axiom
dependency lies in the allowed trio {propext, Classical.choice, Quot.sound}
(in particular: no sorryAx, no Lean.ofReduceBool / Lean.ofReduceNat).
```

To spot-check individual headline theorems with `#print axioms`, create a scratch file and run it in the project environment:

```sh
cat > CheckAxioms.lean <<'EOF'
import Weingarten
#print axioms Weingarten.gram_eq_prod
#print axioms Weingarten.sum_wg
#print axioms Weingarten.sum_sgn_wg
#print axioms Weingarten.wg_sign
#print axioms Weingarten.cancellation_ratio
#print axioms Weingarten.gram_penrose_partner_unique
#print axioms Weingarten.sgnHom_eq_zero_of_penrose
#print axioms Weingarten.orthGram_mulVec_one
#print axioms Weingarten.orthGram_mulVec_detVec
#print axioms Weingarten.sympGramContr_eq_closed
#print axioms Weingarten.Haar.HaarExpectation.integral_entry_mul_star_entry
#print axioms Weingarten.Haar.HaarExpectation.integral_trace_mul_star_trace
#print axioms Weingarten.Haar.HaarExpectation.integral_absTrace_pow_four
#print axioms Weingarten.Haar.w1_eq
EOF
lake env lean CheckAxioms.lean
```

Each line should report `depends on axioms: [propext, Classical.choice, Quot.sound]` (some purely computational lemmas may report fewer). Any `sorryAx` in this list would mean an incomplete proof; none should appear.

To confirm a theorem says what `CLAIMS.md` says it says, open the cited file at the cited declaration name and read the statement; the blueprint PDF (`docs/blueprint.pdf`) gives the prose statement next to each Lean name, and `checkdecls` (gate 3) verifies the name correspondence mechanically.

## What independent verification exists and what does not

**Exists:**

- The Lean kernel check itself: `lake build` re-verifies every proof term on any machine, and the Lean 4 kernel is a small, widely scrutinized trusted core independent of this project.
- The exact-arithmetic cross-check suites (`scripts/verify_all.py`): a second computation path, written against the literature's definitions rather than the Lean code, exhaustive up to the stated size bounds. These guard against a Lean definition quietly diverging from the standard one.
- Continuous integration re-running all four gates on every push — but note the CI is **self-operated**: it runs in the author's own repository under the author's configuration.

**Does not exist:**

- **No external referee report.** No journal or conference review of this development has taken place.
- **No third-party semantic audit.** No independent expert has certified that the Lean definitions (`loops`, `crossings`, the pairing encoding, the Gram matrices, the Haar normalization) mean what the literature means, which is the one thing the kernel cannot check.
- No reproduction of the build by a party other than the author has been recorded.

Such verification is invited. A useful independent audit would: (1) clone the tag, run `lake build` and the three script gates, and confirm they pass; (2) read the definitions listed in [`CLAIMS.md`](CLAIMS.md) Section 2 against Collins–Śniady (2006), Matsumoto (2011, 2013), and Zinn-Justin (arXiv:0907.2719), and confirm they encode the standard objects; (3) read the headline theorem statements against the conventional forms given in `CLAIMS.md` Section 1; and (4) run the `#print axioms` recipe above. Discrepancies of any kind — mathematical, attributional, or bibliographic — are requested via GitHub issue (see "Attribution and bibliography corrections" in `README.md`).
