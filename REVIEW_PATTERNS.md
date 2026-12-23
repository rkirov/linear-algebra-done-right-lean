# Autoformalization review patterns

Recurring issues found while reviewing the autoformalization section-by-section,
with a detector (how to find them) and the standard fix. When asked to
"apply review patterns to Section X", run each detector over that section's file,
fix the hits, then rebuild the section.

Derived from the review-pass commits: 0777fe5 (5D), cf54f39 (5E),
96b53e3 (6A), 53dbf0a (6B). Correct / extend this list as new patterns show up.

---

## P1 — Examples left as prose instead of formalized

- **Symptom:** a `/-! X.Y Example (not formalized ...) -/` comment where the book
  gives a concrete operator/computation that *can* be stated in Lean.
- **Detect:** `rg -n "not formalized" LinearAlgebraDoneRightLean/`
- **Why:** the book's worked examples are the point; leaving them as prose skips
  the formalization work and hides whether mathlib can express them.
- **Fix:** replace the prose with a concrete `def`/`theorem` (e.g. `T_5_57`,
  eigenvalue theorems, the `Tⁿ` closed form). Keep the book's numbering in the
  docstring. If a genuine mathlib gap blocks it, say so explicitly rather than
  silently omitting.
- **Example:** 5.57/5.59/5.60/5.61 in 0777fe5; 6.44 Riesz computation in 53dbf0a.

## P2 — Statement over-specialized below the book's generality

- **Symptom:** matrix size pinned to `Fin 2`/`Fin 3`, or the vector space pinned to
  a concrete `(Fin n → 𝔽)`, or the field pinned to ℝ/ℂ, when the book states the
  result generally or "for some vector space".
- **Detect:** `rg -n "Fin 2|Fin 3" LinearAlgebraDoneRightLean/Section_X.lean` in
  *exercise/theorem statements* (not in concrete worked examples, where a fixed
  size is correct); read against the book to see if it's meant to be general.
- **Why:** narrows the theorem below what the book claims.
- **Fix:** quantify — `{n : ℕ}` over matrix size; `∃ (V : Type) (_ : AddCommGroup V)
  (_ : Module 𝔽 V) (_ : Module.Finite 𝔽 V), …` when the book leaves the space free;
  generalize the field where the proof allows.
- **Example:** 5E.4 (matrix size); 5D.14a/5D.19 (quantify the space) in 0777fe5.

## P3 — Ad-hoc statement instead of the mathlib idiom

- **Symptom:** a hand-rolled statement where mathlib has the canonical predicate.
- **Detect:**
  - commuting operators written `S ∘ₗ T = T ∘ₗ S` → `Commute S T`
  - eigenvector written `T v = μ • v` (with `v ≠ 0`) → `HasEigenvector T μ v`
  - upper-triangular via a flag/span condition → `IsUpperTriangular (matrixOf …)`
  - `rg -n "∘ₗ.*=.*∘ₗ|• v" LinearAlgebraDoneRightLean/Section_X.lean`
- **Why:** matches the rest of mathlib, lets downstream lemmas (`Commute.*`,
  `HasEigenvector.*`, `tfae_upperTriangular`) apply directly.
- **Fix:** restate with the mathlib predicate; convert at the boundary if a
  consumer still needs the old form.
- **Example:** Schur → `IsUpperTriangular` in 53dbf0a (7B converts back via
  `tfae_upperTriangular`); Commute/HasEigenvector refactor in cf54f39.

## P4 — Exercise statement doesn't match the book

- **Symptom:** the Lean statement asserts the wrong thing (e.g. states a form *is*
  an inner product when the exercise is to show it *isn't*, or asserts the wrong
  set of axioms).
- **Detect:** not greppable — read each exercise statement against the PDF
  (`LADR4e.pdf`) before trusting it.
- **Fix:** correct the statement to the book's actual claim.
- **Example:** 6A.3 (not-an-inner-product), 6A.29 (product-form axioms) in 96b53e3;
  5D.16 restated as the book's existential direct-sum form in 0777fe5.

## P5 — Missing exercises or examples

- **Symptom:** the exercise ore example set for a section is incomplete.
- **Detect:** list the exercise numbers present vs. the book's range for the
  section; note gaps. Every number from X.Y should be present in a comment.
- **Fix:** add the missing exercises (stubbed with `sorry` is fine if not proving
  them now), keeping book numbering.
- **Example:** 6A.12b/6A.14/6A.18/6A.25/6A.27–35 added in 96b53e3; full 6B.1–23
  present in 53dbf0a.

## P6 — "Find …" answer exercises collapsed into one theorem

- **Symptom:** an exercise whose book prompt is "Find / Determine / Give an example
  of …" is squashed into a single theorem, entangling the answer with its proof
  obligation.
- **Detect:** exercises phrased as "Find"/"Determine" in the book; check whether the
  Lean form separates the answer from the claim.
- **Fix:** split into an answer `def` (value, may be `sorry`) + a `theorem` stating
  the property that answer satisfies.
- **Example:** 5D.21b/c split into answer-def + property-theorem in 0777fe5.

## P7 — Repeated inline predicate should be extracted

- **Symptom:** the same predicate body (e.g. "is a real inner product",
  "is an inner-product form") written inline across several statements.
- **Detect:** duplicated `fun`/`↔` predicate bodies across exercises in a section.
- **Fix:** extract a named predicate (`IsRealInnerProduct`, `IsInnerProductForm`)
  and reuse it.
- **Example:** predicates extracted in 96b53e3.

## P8 — Naming convention for free scalar/eigenvalue variables

- **Symptom:** a *bound/free* eigenvalue or scalar variable named `lam`.
- **Detect:** `rg -n "\blam\b" LinearAlgebraDoneRightLean/Section_X.lean`
- **Fix:** use `γ` (not \lambda as it is reserved in lean) for the free eigenvalue variable, for
  consistency with the reviewed sections.
- **Example:** `lam → γ` throughout 5D exercises in 0777fe5.

## P9 — Numbered result weakened to its "key step"

- **Symptom:** a numbered theorem from the book is formalized only as the
  intermediate lemma its proof goes through, with the book's actual conclusion
  left in prose. Tell-tale docstring phrasing: "we record the key step", "the
  main ingredient", "which gives …".
- **Detect:** `rg -n "key step|main ingredient|the essential point"
  LinearAlgebraDoneRightLean/`; then check each numbered `/-! X.Y … -/` block
  against the PDF and confirm some declaration actually states X.Y's conclusion.
- **Why:** the section then doesn't contain the result it claims to; downstream
  sections can't cite it, and the gap is invisible to the README progress table.
- **Fix:** keep the intermediate lemma (it is usually reusable) and add the
  book's conclusion as its own theorem, deriving it from the lemma. Rewrite the
  docstring to name both.
- **Example:** 7.26 stated only as `quadratic_pos` (positivity of
  `⟨(T² + bT + cI)v, v⟩`); the book's claim — `T² + bT + cI` is invertible —
  added as `quadratic_isInvertible`.

## P10 — Proof-internal coercion leaking into a statement

- **Symptom:** a hypothesis or conclusion carries a type-synonym lift that only the
  *proof* needs — most often columns of a matrix pushed through
  `(EuclideanSpace.equiv n 𝕜).symm` so Gram–Schmidt applies, in a statement whose
  claim (linear independence, triangularity) is purely algebraic.
- **Detect:** `rg -n "EuclideanSpace.equiv|WithLp.toLp|PiLp" LinearAlgebraDoneRightLean/Section_X.lean`,
  then ask of each hit in a *statement*: does the claim use the ℓ² norm or inner
  product? If not, the lift belongs inside the proof.
- **Why:** a reader must check the round-trip changes nothing, and callers must
  manufacture the lift; `LinearIndependent 𝕜 A.col` is directly mathlib's idiom
  (`Matrix.linearIndependent_cols_iff_isUnit`) while the lifted form is not.
- **Fix:** state the plain form and transfer inside the proof along
  `WithLp.linearEquiv` (`LinearIndependent.map'` in both directions). Prefer
  `A.col`/`A.row` over `Aᵀ i`/eta-expanded lambdas, and `WithLp.toLp 2` over
  `(EuclideanSpace.equiv …).symm` where a lift genuinely is needed (e.g. a norm).
- **Example:** `QR_factorization`, `cholesky_factorization`, 7D.20 and 9.66/9C.19
  restated on `A.col`; the ℓ² lift kept only where Hadamard's inequality measures
  `‖·‖`.

## P11 — "Real and nonnegative" spelled out instead of `ComplexOrder`

- **Symptom:** a statement over `𝕜` (or `ℂ`) encodes Axler's `c ≥ 0` / `c > 0`
  for a scalar `c ∈ 𝔽` by hand: `0 ≤ RCLike.re c`, `0 ≤ RCLike.re c ∧ conj c = c`,
  `0 < re c ∧ im c = 0`, `∃ r : ℝ, 0 ≤ r ∧ c = r`, or an ad-hoc predicate such as
  `HasPosRealDiag`.
- **Detect:** `rg -n "0 [<≤] RCLike\.re|RCLike\.im .* = 0|∃ \S+ : ℝ, 0 [<≤] \S+ ∧ .* = \(" LinearAlgebraDoneRightLean/Section_X.lean`,
  and keep the hits that fall in statements, not proofs.
- **Why:** the book's convention (for `c ∈ ℂ`, `c ≥ 0` means `c` is real and
  nonnegative) is exactly mathlib's scoped order: under `open scoped ComplexOrder`,
  `z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`. The `re`-only form is *weaker* than the
  book (it drops "real"); the conjunction forms are noise.
- **Fix:** put `open scoped ComplexOrder in` before the declaration and state
  `0 ≤ c` / `0 < c`. Proof bridges: `RCLike.nonneg_iff` / `RCLike.pos_iff`
  (`↔ 0 ≤ re ∧ im = 0`), `RCLike.ofReal_nonneg` / `RCLike.ofReal_pos` for real
  casts, `RCLike.conj_eq_iff_im` for realness, `LinearMap.isPositive_iff` /
  `IsPositive.inner_nonneg_left` for `0 ≤ ⟪T v, v⟫`. Leave `∃ c : ℝ, 0 < c` alone
  when `c` is a real constant in the book (a norm bound, an inner-product scale).
- **Example:** 7C `eigenvalue_nonneg` (`0 ≤ re μ ∧ conj μ = μ` → `0 ≤ μ`), 7.38(b),
  7C.5/7C.14, 7B `quadratic_pos`, 6A.1/6A.2, 8D.6, 9.59 `det_positive_nonneg`, 7.61/7.62;
  the ad-hoc `HasPosRealDiag` (QR 7.58, Cholesky 7.63, matrix SVD 7.80) replaced by
  `∀ i, 0 < R i i`.

## P12 — "As in X" result stated only for the construction, not the hypothesis

- **Symptom:** Axler writes "suppose `Tv = s₁⟨v,e₁⟩f₁ + ⋯` is a singular value
  decomposition" (any SVD), but Lean states the result only for the chosen witness
  (`svdBasis`/`svdImage`); or the existence theorem's output has a different shape
  from what later results take as input, so neither feeds the other.
- **Detect:** a recurring hypothesis bundle written out by hand in several statements
  (P7), and existence theorems whose witnesses are re-used by name downstream.
- **Fix:** bundle the hypothesis as a `structure … : Prop` (`IsSVD T s e f`), state the
  existence theorem as `∃ …, IsSVD …` with a named instance (`isSVD_svd`), state the
  consumers on the hypothesis (`IsSVD.adjoint_apply`), and keep the construction as a
  one-line corollary. When a proof only uses a consequence (`T eₖ = sₖ fₖ`), take that.
- **Example:** 7.70/7.75/7.79/7E.8 on `IsSVD`; 7.107 `image_box` for any `e`, `f`; 7.92 `truncSVD s e f`
  and 7.99 `image_ball_eq_ellipsoid` stated for any SVD.

## P13 — Degenerate cases make the statement false, or the conclusion vacuous

- **Symptom:** a statement that is false when `V = 0` or an index type is empty
  (`IsGreatest` of an empty set, "S is unitary" from empty orthonormal lists), or an
  existential conclusion whose witnesses are unconstrained (`∃ h t, T '' E = ellipsoid h t`
  says nothing like "is an ellipsoid"). Set comparisons that drop multiplicity belong here too.
- **Detect:** for each statement, plug in `V = 0` / `n = 0`; for each `∃` conclusion,
  check that the book's side conditions (orthonormal basis, positive numbers) are stated.
- **Fix:** add `[Nontrivial V]` or tie lists to `OrthonormalBasis (Fin (finrank 𝕜 V))`;
  name the property (`IsEllipsoid`) and conclude it; compare sorted lists or multisets.
- **Example:** 7F.2, 7F.27, 7F.29b, 7.99/7.101; 7.104/7.107 conclude `IsParallelepiped`/`IsBox`;
  7.88(b) "max" as `IsGreatest` (not `sSup`); 7F.32 `OrthonormalBasis` instead of `Orthonormal` + count.
  9C.4 needs `[Nontrivial E]`; 9D.10(a) needs both spaces nonzero.

## P14 — Docstrings that argue instead of state

- **Symptom:** a docstring of many lines defending why the statement is phrased as it is
  ("Two things about the phrasing…", "the set reading would be false…"), repeated across
  sibling exercises.
- **Detect:** doc blocks of 10+ lines; phrases like "legitimate because", "which is how".
- **Fix:** one or two lines with the book's claim, plus at most one sentence on a
  departure from the book. Reasoning goes in the commit message or here.
- **Example:** 7E docstrings trimmed alongside the `IsSVD` change.

## P15 — One direction, or the "furthermore" clause, silently dropped

- **Symptom:** the book says "if and only if", "with equality iff …", "unique", or
  "null T = …", and Lean has one implication or one inclusion.
- **Detect:** for each numbered result, count the claims in the book's box and match
  them one by one; `grep` the docstring for "iff", "equality", "unique".
- **Fix:** state the full claim, or add a companion theorem (`…_eq_iff`, `…_unique`).
- **Example:** 6.61 `minimizing_distance_eq_iff`; 4.13 `fta_factorization_unique`;
  1.35(a),(d) "subspace iff `b = 0`"; 3.12(c) `null D` = the constants.

## P16 — The statement or docstring gives away the exercise

- **Symptom:** `¬ ∀ …` or "Counterexample: …" for a "prove or give a counterexample"
  exercise; the value to compute written in the theorem or its docstring.
- **Detect:** on `main`, read the exercise as a student: is the answer visible?
- **Fix:** `def exercise_X : Decidable (∀ …)` for prove-or-counterexample (quantify over
  the space inside the proposition); a named answer `def` plus a theorem about it (P6)
  for "find / evaluate / describe".
- **Example:** 1B.6, 5C.1, 6A.1, 6A.24, 8D.8, 9A.6, 9B.4, 9C.1; 3F.14, 3F.15.

## P17 — Two definitions said to agree only in prose

- **Symptom:** a numbered result uses a mathlib definition that differs from Axler's,
  and a comment claims they are equivalent.
- **Detect:** comments with "is the same as", "equivalent to the book's", "encodes".
- **Fix:** prove the bridge, then prove the numbered result from Axler's definition.
- **Example:** 9.32 `inversions` vs `Equiv.Perm.sign`; 2C.7 `mem_U_2C_7` (coefficient
  condition ↔ the integral is zero); 9.41, 9.71.
