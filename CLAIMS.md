# Claims

This document states exactly what is proved in this repository, where each proof lives, and which standard questions do not apply. Repository: [github.com/SciSolv/weingarten-lean](https://github.com/SciSolv/weingarten-lean), tag `v2.2.1`. Every claim below is checkable against the repository bytes: each theorem is cited by its Lean declaration name and file path. See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for the verification recipe.

## 1. Main theorems

Throughout, `S_n` is the symmetric group, `c(σ)` the number of cycles of `σ`, and (for the unitary case) `N` a real parameter with `N > n − 1`. The Weingarten function `Wg(σ, N)` is defined as the `σ`-coefficient of the inverse of the Gram element in the group algebra `ℝ[S_n]` (see Section 2).

**(a) Jucys–Murphy factorization.** In the group algebra over any commutative ring, for any parameter `N`,

    G_n(N) := Σ_{σ ∈ S_n} N^{c(σ)} σ  =  ∏_{i=1}^{n} (N + K_i),

where the `K_i` are the (dual-convention) Jucys–Murphy elements `K_i = Σ_{j>i} (i j)`.
Lean: `Weingarten.gram_eq_prod`, `Weingarten/Gram.lean:205`.

**(b) Sum rules** (for real `N > n − 1`):

    Σ_{σ ∈ S_n} Wg(σ, N)          = ∏_{j=0}^{n−1} (N + j)^{−1}
    Σ_{σ ∈ S_n} sgn(σ) Wg(σ, N)   = ∏_{j=0}^{n−1} (N − j)^{−1}

Lean: `Weingarten.sum_wg` (`Weingarten/SumRules.lean:37`) and `Weingarten.sum_sgn_wg` (`:55`).

**(c) Strict sign theorem.** For `N > n − 1` and every `σ`,

    (−1)^{n − c(σ)} · Wg(σ, N) > 0,

i.e. `Wg` never vanishes in this range and its sign equals `sgn(σ)`.
Lean: `Weingarten.wg_sign`, `Weingarten/Parity.lean:845`.

**(d) Cancellation ratio.** For `N > n − 1`,

    ( Σ_σ Wg(σ,N) ) / ( Σ_σ |Wg(σ,N)| )  =  ∏_{j=0}^{n−1} (N − j)/(N + j).

Lean: `Weingarten.cancellation_ratio`, `Weingarten/ClosedForm.lean:49` (with `Weingarten.sum_abs_wg` at `:42`).

**(e) Below threshold (conditional on a Penrose partner).** Call `w` a Penrose partner of the Gram element `G` if `GwG = G` and `wGw = w` (the definition `Weingarten.IsPenrosePair`, `Weingarten/BelowThreshold.lean:189`). Any two Penrose partners of `G` coincide (`Weingarten.gram_penrose_partner_unique`, `:225`, via the central position of `G`: `Weingarten.gram_central`, `Weingarten/Gram.lean:255`). For integer `1 ≤ N < n` the Gram element is not invertible (`Weingarten.not_isUnit_gram`, `Weingarten/BelowThreshold.lean:103`; for `−(n−1) ≤ N ≤ 0` see `Weingarten.not_isUnit_gram_neg`), and the signed sum of any Penrose partner vanishes exactly: `Weingarten.sgnHom_eq_zero_of_penrose` (`:260`), with the sum rules in conditional form `Weingarten.sum_wg_of_penrose` and `Weingarten.sum_sgn_wg_of_penrose`. **These theorems are conditional: no Penrose partner is constructed below threshold in Lean.**

**(f) Orthogonal absorption identities.** On the set of pairings of `2n` points (encoded in `Weingarten/Pairings.lean`), the orthogonal Gram matrix `G^O(p,q) = N^{loops(p,q)}` absorbs the all-ones vector with eigenvalue the even-rising factorial `N(N+2)⋯(N+2n−2)` and a determinant-like alternating vector with eigenvalue the falling factorial `N(N−1)⋯(N−n+1)`.
Lean: `Weingarten.orthGram_mulVec_one` (`Weingarten/OrthogonalGram.lean:806`) and `Weingarten.orthGram_mulVec_detVec` (`:1149`), with `Weingarten.rowSum_eq_evenRising` (`:798`); conditional consequences for any matrix Penrose partner: `Weingarten.evenRising_smul_vecMul_one_of_partner`, `Weingarten.fallingFact_smul_vecMul_detVec_of_partner`.

**(g) Crossing-sign factorization of the symplectic Gram.** The matrix obtained by contracting the standard antisymmetric form along the chords of two pairings equals the closed form

    G^{Sp}(p, q) = ε(p) · ε(q) · (−1)^n · (−2M)^{loops(p,q)},

where `ε` is the crossing parity `(−1)^{crossings}`. This is an identity of integer matrices, entry by entry.
Lean: `Weingarten.sympGramContr_eq_closed`, `Weingarten/SymplecticGram.lean:2780` (definitions `sympGramContr`, `sympGramClosed` in the same file; matrix-level conjugation form `Weingarten.sympGramClosed_factor`, `:94`).

**(h) The U(N) Haar-integration bridge, at degrees n = 1, 2 only.** With `E` any normalized bi-invariant linear functional on `C(U(N), ℂ)` (interface `Weingarten/Haar/HaarExpectation.lean`; inhabited for all `N` from Mathlib's Haar measure by `Weingarten.Haar.haarExpectation`, `Weingarten/Haar/HaarConstruction.lean:145`):

- `E[U_{ij} · conj(U_{kl})] = δ_{ik} δ_{jl} / N` — `Weingarten.Haar.HaarExpectation.integral_entry_mul_star_entry`, `Weingarten/Haar/MatrixEntryIntegrals.lean:548`;
- `E|Tr U|² = 1` — `Weingarten.Haar.HaarExpectation.integral_trace_mul_star_trace`, same file;
- `E|Tr U|⁴ = 2` for `N ≥ 2` — `Weingarten.Haar.HaarExpectation.integral_absTrace_pow_four`, `Weingarten/Haar/EntryIntegralsTwo.lean:749`;
- the Weingarten values at `n = 1, 2`: `1/N`, `1/(N²−1)`, `−1/(N(N²−1))` — `Weingarten.Haar.wg_one_apply`, `Weingarten.Haar.wg_two_one`, `Weingarten.Haar.wg_two_swap`, `Weingarten/Haar/WeingartenValues.lean`;
- one-matrix-model coefficients `w₁ = 1/2`, `w₂ = w₃ = w₄ = 0` for `N ≥ 2` — `Weingarten.Haar.w1_eq` through `Weingarten.Haar.w4_eq`, `Weingarten/Haar/OneMatrixModel.lean`.

## 2. Where the definitions live

- Gram element `Σ N^{c(σ)} σ`: `Weingarten.gram`, `Weingarten/Gram.lean`.
- Jucys–Murphy elements: `Weingarten.jm`, `Weingarten/JucysMurphy.lean`.
- Weingarten element and function (inverse of the Gram element for `N > n − 1`, invertibility via an `ℓ¹`-norm Neumann argument): `Weingarten.wgElement`, `Weingarten.wg` in `Weingarten/WeingartenFunction.lean`; invertibility `Weingarten.isUnit_gram`, `Weingarten/L1Norm.lean:178`.
- Pairings, loop count, crossing count, crossing parity: `Weingarten.Pairing`, `Weingarten.Pairing.loops`, `Weingarten.Pairing.crossings`, `Weingarten.epsVec` in `Weingarten/Pairings.lean`.
- Orthogonal Gram `N^{loops}`: `Weingarten.orthGram`, `Weingarten/OrthogonalGram.lean`.
- Symplectic Gram, contraction and closed forms: `Weingarten.sympGramContr`, `Weingarten.sympGramClosed`, `Weingarten/SymplecticGram.lean`.
- Penrose-pair condition: `Weingarten.IsPenrosePair`, `Weingarten/BelowThreshold.lean`.
- Haar expectation interface and construction: `Weingarten/Haar/HaarExpectation.lean`, `Weingarten/Haar/HaarConstruction.lean`.

## 3. Scope: which groups

- **U(N):** the algebraic layer (items 1a–1e) is fully formalized; the Haar-integration layer is formalized **only at degrees n = 1 and n = 2** (item 1h). The general-`n` Collins–Śniady moment formula is **not** formalized, under any name.
- **O(N):** the Gram matrix on pairings and its absorption identities are formalized as exact matrix identities over any commutative ring (item 1f). **No O(N) Haar integration is formalized.**
- **Sp(M):** the symplectic Gram algebra — the crossing-sign factorization (item 1g) and its conditional sum rules — is formalized. The **integral reading over Sp(M) Haar measure is NOT formalized**: the blueprint (`blueprint/src/content.tex`, remark "Integral reading: expected Pfaffians of skew compressions") states explicitly that the displayed expected-Pfaffian formula is a prose-only derivation, conditional on the standard Sp(M) Haar–Weingarten moment formula, which is itself outside the formalized scope; it is exact-checked numerically at selected cases (`scripts/pfaffian_reading_checks.py`) and carries no Lean proof. Sp(M) Haar measure appears nowhere in the Lean code.

## 4. Coupling ranges — N/A

Not applicable: the repository contains no lattice gauge action and no coupling-dependent phase claims. The one β-dependent statement, the one-link kernel positivity `Z(β) = ∫ e^{β·Re Tr U} dU > 0` (`Weingarten/Haar/HonestKernel.lean`), holds for all real β and asserts no coupling-range behavior.

## 5. Wilson measure — N/A

Not applicable: no plaquette action or Wilson lattice measure is defined. The only measure in the development is the exact normalized Haar measure on a single copy of U(N) (and its finite products, `Weingarten/Haar/ProductHaar.lean`).

## 6. Volume dependence — N/A

Not applicable: there is no lattice and no volume. All statements concern a single compact group or finite combinatorial index sets; the only size parameters are the degree `n` and the matrix dimension `N` (or rank `M`), which appear explicitly in every formula.

## 7. Transfer operators — N/A

Not applicable: no transfer matrix, Hamiltonian, or spectral-gap statement of any kind is defined or claimed anywhere in the development.

## 8. Axioms evidence

`scripts/AxiomsAudit.lean` walks every constant whose name root is `Weingarten` in the compiled environment and collects, via `Lean.collectAxioms`, the complete axiom dependencies of each; it exits nonzero if anything outside `propext`, `Classical.choice`, `Quot.sound` appears — which in the same pass excludes any `sorry` (`sorryAx`) and any `native_decide` (`Lean.ofReduceBool` / `Lean.ofReduceNat`). Result on the v2.2.1 tree (elapsed time is machine-dependent; the constant count is not):

    AxiomsAudit: PASS -- 1252 Weingarten constants audited; every axiom
    dependency lies in the allowed trio {propext, Classical.choice, Quot.sound}
    (in particular: no sorryAx, no Lean.ofReduceBool / Lean.ofReduceNat).

CI re-runs this audit on every push (`.github/workflows/blueprint.yml`).

## 9. Literature positioning

The mathematics formalized here is classical. The unitary Weingarten function and its expansion are due to Collins (2003, arXiv:math-ph/0205010); the general treatment across the unitary, orthogonal, and symplectic groups, including the general-`n` moment formula (not formalized here), is Collins–Śniady (2006, arXiv:math-ph/0402073). The orthogonal Weingarten function is studied in Collins–Matsumoto (2009, arXiv:0903.5143) and Collins–Matsumoto (2017, arXiv:1701.04493); the odd-Jucys–Murphy factorization of the orthogonal Gram is Matsumoto (2011, arXiv:1001.2345); the ε-twisted symplectic Weingarten function and the two-argument symplectic Gram are Matsumoto (2013, arXiv:1301.5401); the pseudo-inverse/Jucys–Murphy route is Zinn-Justin (arXiv:0907.2719).

One attribution-precision note is on record in the blueprint (`blueprint/src/content.tex`, "Attribution" front matter): Collins–Matsumoto (arXiv:2510.21186, §3.2) state the group-algebra invertibility root set `{0, …, n−1}` for **nonnegative** parameter, and the same paper's display (3.2) gives the sign-twist symmetry `Wg(σ, −z) = (−1)^n sgn(σ) Wg(σ, z)` on the invertible range; the blueprint records that for an **unrestricted** real or complex parameter the singular set is the full integer band `{−(n−1), …, n−1}` (already at `n = 2`, `z = −1` there is an explicit zero divisor), so the positive-only root set requires the nonnegativity qualification made explicit in this repository — as printed, for unrestricted parameter, it would conflict with that paper's own display (3.2). The same paper's proof of its Lemma 2.2 displays the rising sum rule as classical. A few below-threshold statements formalized here (the exact vanishing of the signed sum, the two-line Penrose evaluations, the alternating-element witness) have not been located displayed in the literature; they are presumed routine, no novelty is inferred from absence, and a reference request is standing (see "Attribution and bibliography corrections" in `README.md`).

**Priority.** One priority statement is made, and only in this narrow, dated, falsifiable form: *as of August 2026 we are aware of no other formalization of Weingarten calculus in any proof assistant.* The basis is that Mathlib at the pinned commit contains no Weingarten and no Jucys–Murphy material; that a code search of Lean repositories returns only this one; and that the nearest Lean projects that would use Weingarten calculus either stop at first-moment twirling (`Hayata-Yamasaki-Group/lean-quantum`, whose Haar source was read in full) or explicitly record it as a gap they assume rather than prove (`QudeLeap/Lean-QuantumAlg`: "remains a Mathlib gap and is left as an assumed hypothesis throughout"). This is a statement about a search, not a proof of priority; it is falsified by any formalization, in any proof assistant, of the Weingarten function or of Haar moment formulas beyond the first moment. The method, the full evidence, and the unswept corpora (Isabelle AFP by site search, Mizar, HOL Light, HOL4, PVS, Metamath, non-default branches, private repositories) are recorded in [`PRIORITY_AUDIT.md`](PRIORITY_AUDIT.md). No other priority, novelty, or completeness claim is made anywhere in this repository: it does not claim to be the only or the most complete formalization of anything, and it claims no new mathematics.

## 10. What is NOT claimed

This repository proves no new mathematics; every formalized statement is either classical or an elementary consequence of classical results, and where a statement has not been located in print it is presumed known or routine. The general-`n` Collins–Śniady moment formula — the theorem most people mean by "Weingarten calculus" — is not formalized at any degree beyond `n = 2`, and no Haar integration is formalized for O(N) or Sp(M) at all; the symplectic expected-Pfaffian reading is prose, conditional, and unformalized (Section 3). The character-theoretic apparatus of the subject — irreducible characters, zonal polynomials, Gelfand pairs, zonal spherical functions — is not formalized; the below-threshold results are conditional on a Penrose partner rather than derived from a constructed pseudo-inverse. A Lean proof certifies that the theorems follow from the repository's definitions; the claim that those definitions (the loop count, the crossing parity, the pairing encoding, the Haar normalization) match the literature's is supported by inspection against the cited sources and by independent exact-arithmetic recomputation (`scripts/verify_all.py`, exhaustive up to stated size bounds), not by machine-checked equivalence with any other formal development. Nothing here concerns lattice gauge theory, coupling constants, infinite volume, or spectral gaps, and no statement about physical systems is made. Finally, all verification to date is self-operated by the author; no external referee report or third-party audit exists (see [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md)).
