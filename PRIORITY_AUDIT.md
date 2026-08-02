# Priority-claim audit — Weingarten-lean

**Audit conducted 2026-08-02. Owner ruling: ADOPT the narrowed claim (2026-08-02).**

Under this program's priority-claim gate, the no-priority-claim default may be
overruled only by an explicit owner ruling at a gate, following a written
accuracy-and-truthfulness audit, with both recorded. This file is that audit and
that record. The adopted claim appears in `README.md` and `CLAIMS.md` §9.

## The claim, as adopted

> As of August 2026 we are aware of no other formalization of Weingarten
> calculus in any proof assistant. Mathlib at the pinned commit contains no
> Weingarten and no Jucys–Murphy material; a code search of Lean repositories
> for Weingarten calculus returns only this one; and the nearest Lean projects
> that would use it — quantum-information developments formalizing Haar
> integration — either stop at first-moment twirling or explicitly record
> Weingarten calculus as a gap they assume rather than prove. This is a
> statement about a search, not a proof of priority; see `PRIORITY_AUDIT.md`
> for method, evidence, and limits. Corrections and pointers to earlier or
> parallel work are actively solicited.

## The claim previously in README.md, and why it was replaced

> "To the best of a careful (but finite) search, this is the first end-to-end,
> computer-verified account of this foundational layer in any proof assistant."

Withdrawn 2026-08-02. Not because it was found false, but because it was not
**checkable**: "this foundational layer" and "end-to-end" have no referent a
reader can test, so the sentence could be neither confirmed nor refuted. The
adopted wording states what was searched and names a single fact that would
falsify it.

## Evidence

### 1. Mathlib at the pin — authoritative, local

Case-insensitive search of the vendored Mathlib source at
`94fba23a1390006d2c960739fec79a580e947d85` for `weingarten` and `jucys`:
**zero occurrences of either, in any file.** Mathlib carries the unitary group
(`Matrix.unitaryGroup`) and Haar measure, but no Weingarten function, no
Weingarten calculus, no Jucys–Murphy elements. Independently re-confirmed by
code search against `leanprover-community/mathlib4` (0 hits).

### 2. Lean-Quantum — read in full, at source

`arXiv:2607.05492`, *Lean-Quantum: Toward AI-Assisted Formalization of Quantum
Information* (Kasaura et al., 2026-07-06), repo
`Hayata-Yamasaki-Group/lean-quantum`. This was the single most likely place a
competing formalization could live, and it was checked at the source rather
than from the abstract. Exactly one Haar-related file exists:
`Quantum/QuantumEntropy/HaarUnitary.lean` (870 lines), read in full. Its
complete content is: compactness of U(d); the normalized Haar measure
(`haarUnitary`); measurability/integrability of conjugation; the twirl identity
`∫ u X u* du = (tr X / dim) • 1`; Schur orthogonality
`∫ u_ij conj(u_kl) du = δ_ik δ_jl / dim`, derived as a corollary of the twirl at
a rank-one operator; tensor-factor twirls; and Jensen/Stinespring lemmas.

**Every integral in that file is first-moment** — linear in `U` and linear in
`conj U`. Its Schur orthogonality is exactly the `n = 1` Weingarten case, where
`Wg(e, d) = 1/d` and no permutation sum or Gram pseudo-inverse arises. There is
no second moment, no `E[U^{⊗2} X (U*)^{⊗2}]`, no commutant decomposition, no
Weingarten function, no symmetric-group sum, no general `n`. Repo-scoped search
for `weingarten`, `collins`, `sniady`, `design`: zero hits.

### 3. The one genuine competitor — and its own disclaimer

Code search surfaced `QudeLeap/Lean-QuantumAlg` (mirrored at
`Vilin97/lean-pool`), a substantial Lean 4 quantum-algorithms library working on
barren plateaus — precisely the setting where Weingarten calculus is the normal
tool. Its files were read. It **explicitly records Weingarten calculus as a gap
it assumes rather than proves**, in its own words:

- `LieAlgebraicBP.lean`: "The first-principles derivation of the variance law
  itself ([RBS+23], via Weingarten calculus / t-designs) remains a Mathlib gap
  and is left as an assumed hypothesis throughout."
- `Trainability.lean`: "the hard Haar / t-design / Weingarten input (the
  variance bound) is bundled as a hypothesis."
- `Util/Haar.lean`: "The general second-moment / SWAP commutant (t=2) and
  arbitrary t-designs are tracked as follow-up work."

What it does prove is finite-group averaging: twirls over finite subgroups as
commutant projections, the single-qubit Pauli 1-design identity, and a "doubled
twirl" over the 48-element binary octahedral group giving concrete second
moments — with the 2-design/commutant-completeness bridge itself kept as a named
hypothesis. That is a finite-group sum with the design property assumed, not a
Haar integral evaluated by a Weingarten function.

This is the strongest evidence in the audit, and it is affirmative rather than
absential: a project that wanted Weingarten calculus in Lean, looked, and
recorded its absence.

### 4. Negative sweeps

Zero hits for Weingarten in: `mathlib4`; Coq (`.v`); Isabelle (`.thy`); Agda.
Two further Lean quantum papers checked and cleared (arXiv:2605.16523 Lean-QEC;
arXiv:2510.08672 Generalized Quantum Stein's Lemma). Seven GitHub Lean hits for
"Weingarten" resolve to: the two QudeLeap/lean-pool copies above, this
repository, and differential-geometry files using the unrelated homonym (the
Weingarten map / shape operator of surface theory). Existing Weingarten
implementations that surfaced (`IntHaar`, `intU`) are Mathematica/Sage
computer-algebra packages, not proof assistants, and so fall outside the
claim's scope.

## Limits — stated so a reader can weigh the claim

- The Isabelle AFP site search is JavaScript-rendered and could not be queried
  directly; the fallback was code search over `.thy` files plus web search.
  An AFP entry under different terminology would not have surfaced.
- Mizar, HOL Light, HOL4, PVS, and Metamath were not individually swept.
- GitHub code search covers default branches of public repositories only. A
  work-in-progress branch, a private repository, or an unpublished development
  would not appear.
- The Lean Zulip archive was not searched directly.
- Section IV.3 of the Lean-Quantum paper was not read in full prose (the HTML
  fetch truncated); the source file was read at 100%, and the repository is
  ground truth for what is formalized.
- Absence of search hits is not proof of absence. The claim is scoped to a
  search and says so.

**What would falsify the claim:** any formalization, in any proof assistant, of
the Weingarten function or of unitary/orthogonal/symplectic Haar moment formulas
beyond the first moment, predating or concurrent with this development. One such
artifact refutes it, and a report of one is welcome (see the README's
attribution section).

## Ruling

**Owner ruling, 2026-08-02: ADOPT** the narrowed wording quoted at the top of
this file, after the Lean-Quantum gap was closed by reading that project's Haar
source in full. The default no-priority rule is overruled for this one claim,
on this evidence, on this date. Re-audit at the next gate that touches the
public claim surface; the audit is stale-dated, not permanent.
