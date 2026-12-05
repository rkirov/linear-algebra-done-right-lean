module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Data.List.TFAE
public import LinearAlgebraDoneRightLean.Section_7B
public import LinearAlgebraDoneRightLean.Section_7C
public import Mathlib.Tactic.Linter.Style
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 7D: Isometries, Unitary Operators, and Matrix Factorization
-/

@[expose] public section

namespace LADR.Section_7D

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate Matrix
/- Axler's "positive" for a scalar in `𝔽` means a positive *real*; `ComplexOrder` makes
`0 < c` say exactly that (`RCLike.pos_iff`). -/
open scoped ComplexOrder
open Module (finrank)
open Module.End (HasEigenvalue HasEigenvector)

variable {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-! # Isometries -/

/-! 7.44 Definition: isometry

A linear map {lit}`S ∈ ℒ(V, W)` is an *isometry* if {lit}`‖S v‖ = ‖v‖` for every
{lit}`v` — i.e. it preserves norms. This is mathlib's {name}`Isometry` predicate
applied to the underlying function: for a linear map the distance-preserving and
norm-preserving conditions agree ({name}`AddMonoidHomClass.isometry_iff_norm`), so
we use {lit}`Isometry S` throughout and get {name}`Isometry.injective` and the rest
of the mathlib API for free. (Norm-preserving linear maps *bundled as a type* are
{name}`LinearIsometry`; a predicate on a given {lit}`S ∈ ℒ(V, W)` is what the
characterizations below need.) -/

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- Axler's form of the definition. -/
theorem isometry_iff_norm (S : V →ₗ[𝕜] W) : Isometry S ↔ ∀ v, ‖S v‖ = ‖v‖ :=
  AddMonoidHomClass.isometry_iff_norm S

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
theorem isometry_norm_map {S : V →ₗ[𝕜] W} (h : Isometry S) (v : V) : ‖S v‖ = ‖v‖ :=
  (isometry_iff_norm S).mp h v

/-! 7.45 Example: if {lit}`S` maps an orthonormal basis {lit}`e₁, …, eₙ` of
{lit}`V` to an orthonormal list {lit}`g₁, …, gₙ` in {lit}`W`, then {lit}`S` is an
isometry.

Axler's proof: write {lit}`v = ⟨v, e₁⟩e₁ + ⋯ + ⟨v, eₙ⟩eₙ` (7.46, i.e. 6.30(a)), so
{lit}`‖v‖² = |⟨v, e₁⟩|² + ⋯ + |⟨v, eₙ⟩|²` (7.47, 6.30(b)). Applying {lit}`S` gives
{lit}`S v = ⟨v, e₁⟩g₁ + ⋯ + ⟨v, eₙ⟩gₙ`, so {lit}`‖S v‖²` is the same sum (7.48, 6.24). -/

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
@[avoiding LinearMap.norm_map_iff_inner_map_map]
theorem isometry_of_orthonormal_image_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] W)
    (h : Orthonormal 𝕜 (fun i => S (b i))) : Isometry S := by
  refine (isometry_iff_norm S).mpr fun v => ?_
  -- 7.46 with S applied: S v = ⟨v, e₁⟩ S e₁ + ⋯ + ⟨v, eₙ⟩ S eₙ
  have hSv : S v = ∑ i, ⟪b i, v⟫_𝕜 • S (b i) := by
    conv_lhs => rw [LADR.Section_6B.orthonormalBasis_repr b v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  -- 7.47 and 7.48: both squared norms equal ∑ |⟨v, eₖ⟩|²
  have h2 : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hSv, LADR.Section_6B.norm_sq_sum_orthonormal h, LADR.Section_6B.parseval b v]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-! 7.49 Characterizations of isometries

For {lit}`S ∈ ℒ(V, W)` with orthonormal bases {lit}`e` of {lit}`V` and {lit}`f`
of {lit}`W`, the following are equivalent:
(a) {lit}`S` is an isometry;
(b) {lit}`S* S = I`;
(c) {lit}`⟨S u, S v⟩ = ⟨u, v⟩` for all {lit}`u, v`;
(d) {lit}`S e₁, …, S eₙ` is an orthonormal list;
(e) the columns of {lit}`ℳ(S, e, f)` form an orthonormal list in {lit}`𝔽ᵐ`.

Axler proves the cycle (a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (a). (a) ⟹ (b): for an
isometry, {lit}`⟨(I − S*S)v, v⟩ = ‖v‖² − ‖Sv‖² = 0`, so the self-adjoint operator
{lit}`I − S*S` is {lit}`0` by 7.16. (b) ⟹ (c): {lit}`⟨Su, Sv⟩ = ⟨S*Su, v⟩ = ⟨u, v⟩`.
(c) ⟹ (d) is immediate. (d) ⟺ (e) is 7.50: column {lit}`k` of {lit}`ℳ(S, e, f)` is the
coordinate vector of {lit}`S eₖ` in the basis {lit}`f`. (d) ⟹ (a) is Example 7.45. -/

/-- (a) ⟹ (b): an isometry satisfies {lit}`S* S = I`, by 7.16 applied to the
self-adjoint operator {lit}`I − S* S`. -/
@[avoiding LinearMap.norm_map_iff_inner_map_map]
theorem adjoint_comp_self_of_isometry {S : V →ₗ[𝕜] W} (h : Isometry S) : S∗ ∘ₗ S = 1 := by
  have hsym : (1 - S∗ ∘ₗ S : V →ₗ[𝕜] V).IsSymmetric := by
    intro u v
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply, inner_sub_left,
      inner_sub_right, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  -- ⟨(I − S*S)v, v⟩ = ‖v‖² − ‖Sv‖² = 0
  have hzero : ∀ v, ⟪(1 - S∗ ∘ₗ S : V →ₗ[𝕜] V) v, v⟫_𝕜 = 0 := by
    intro v
    rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply, inner_sub_left,
      LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      isometry_norm_map h v, sub_self]
  have h0 := (LADR.Section_7A.symmetric_inner_map_self_eq_zero hsym).mp hzero
  exact (sub_eq_zero.mp h0).symm

/-- (b) ⟹ (c), and its converse: preserving inner products is equivalent to
{lit}`S* S = I`, since {lit}`⟨S u, S v⟩ = ⟨S* S u, v⟩`. -/
theorem inner_iff_adjoint_comp (S : V →ₗ[𝕜] W) :
    (∀ u v, ⟪S u, S v⟫_𝕜 = ⟪u, v⟫_𝕜) ↔ S∗ ∘ₗ S = 1 := by
  constructor
  · intro h; ext u
    refine ext_inner_right 𝕜 fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, Module.End.one_apply, h]
  · intro h u v
    have hu := LinearMap.congr_fun h u
    rw [LinearMap.comp_apply, Module.End.one_apply] at hu
    rw [← LinearMap.adjoint_inner_left, hu]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- 7.50: with {lit}`A = ℳ(S, e, f)`, the Euclidean inner product of columns {lit}`k` and
{lit}`r` of {lit}`A` is {lit}`⟨∑ⱼ Aⱼₖ fⱼ, ∑ⱼ Aⱼᵣ fⱼ⟩ = ⟨S eₖ, S eᵣ⟩`. -/
theorem inner_cols_toMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : OrthonormalBasis ι 𝕜 V) (f : OrthonormalBasis κ 𝕜 W) (S : V →ₗ[𝕜] W) (k r : ι) :
    ⟪(WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis f.toBasis S).col k) : EuclideanSpace 𝕜 κ),
      (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis f.toBasis S).col r) :
        EuclideanSpace 𝕜 κ)⟫_𝕜 = ⟪S (e k), S (e r)⟫_𝕜 := by
  -- the entries are `Aⱼₖ = ⟨fⱼ, S eₖ⟩`, and `⟨u, v⟩ = ∑ⱼ ⟨u, fⱼ⟩ ⟨fⱼ, v⟩` (6.30)
  rw [LADR.Section_6B.inner_eq_sum_inner_mul_inner f (S (e k)) (S (e r)), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.col_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply, RCLike.inner_apply]
  rw [inner_conj_symm, mul_comm]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- (d) ⟺ (e), by 7.50: the columns of {lit}`ℳ(S, e, f)` have the same inner products as
the vectors {lit}`S e₁, …, S eₙ`. -/
theorem orthonormal_image_iff_orthonormal_columns {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : OrthonormalBasis ι 𝕜 V) (f : OrthonormalBasis κ 𝕜 W) (S : V →ₗ[𝕜] W) :
    Orthonormal 𝕜 (fun i => S (e i)) ↔
      Orthonormal 𝕜 (fun j =>
        (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis f.toBasis S).col j) :
          EuclideanSpace 𝕜 κ)) := by
  simp only [orthonormal_iff_ite, inner_cols_toMatrix e f S]

/-- 7.49 in full: all five conditions of the book, as one {name}`List.TFAE`, proved by
Axler's cycle (a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (a). -/
@[avoiding LinearIsometry.orthonormal_comp_iff, LinearMap.norm_map_iff_inner_map_map]
theorem tfae_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : OrthonormalBasis ι 𝕜 V) (f : OrthonormalBasis κ 𝕜 W) (S : V →ₗ[𝕜] W) :
    [Isometry S,
      S∗ ∘ₗ S = 1,
      ∀ u v, ⟪S u, S v⟫_𝕜 = ⟪u, v⟫_𝕜,
      (Orthonormal 𝕜 fun i => S (e i)),
      (Orthonormal 𝕜 fun j =>
        (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis f.toBasis S).col j) :
          EuclideanSpace 𝕜 κ))].TFAE := by
  -- (a) ⟹ (b): 7.16 applied to `I − S* S`
  tfae_have 1 → 2 := adjoint_comp_self_of_isometry
  -- (b) ⟹ (c): ⟨S u, S v⟩ = ⟨S* S u, v⟩ = ⟨u, v⟩
  tfae_have 2 → 3 := (inner_iff_adjoint_comp S).mpr
  -- (c) ⟹ (d): ⟨S eⱼ, S eₖ⟩ = ⟨eⱼ, eₖ⟩
  tfae_have 3 → 4 := fun h => by
    rw [orthonormal_iff_ite]
    intro i j
    rw [h]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  -- (d) ⟹ (e): 7.50
  tfae_have 4 → 5 := (orthonormal_image_iff_orthonormal_columns e f S).mp
  -- (e) ⟹ (a): 7.50, then Example 7.45
  tfae_have 5 → 1 := fun h =>
    isometry_of_orthonormal_image_isometry e S ((orthonormal_image_iff_orthonormal_columns e f S).mpr h)
  tfae_finish

/-- (a) ⟺ (b) of 7.49. -/
theorem isometry_iff_adjoint_comp (S : V →ₗ[𝕜] W) :
    Isometry S ↔ S∗ ∘ₗ S = 1 :=
  (tfae_isometry (stdOrthonormalBasis 𝕜 V) (stdOrthonormalBasis 𝕜 W) S).out 1 2

/-- (a) ⟺ (c) of 7.49: an isometry is exactly an inner-product-preserving map. -/
theorem isometry_iff_inner (S : V →ₗ[𝕜] W) :
    Isometry S ↔ ∀ u v, ⟪S u, S v⟫_𝕜 = ⟪u, v⟫_𝕜 :=
  (tfae_isometry (stdOrthonormalBasis 𝕜 V) (stdOrthonormalBasis 𝕜 W) S).out 1 3

/-- (a) ⟺ (d) of 7.49: {lit}`S` is an isometry iff it carries some (hence any)
orthonormal basis to an orthonormal list. -/
theorem isometry_iff_orthonormal_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] W) :
    Isometry S ↔ Orthonormal 𝕜 (fun i => S (b i)) :=
  (tfae_isometry b (stdOrthonormalBasis 𝕜 W) S).out 1 4

/-! # Unitary Operators -/

/-! 7.51 Definition: unitary operator

An operator {lit}`S ∈ ℒ(V)` is *unitary* if it is an invertible isometry. Since
{lit}`V` is finite-dimensional, every isometry is already invertible (injective +
finite dimension ⟹ bijective), so the word "invertible" is redundant here.

In finite dimensions {lit}`ℒ(V)` is a star ring with the adjoint as star
({name}`LinearMap.star_eq_adjoint`), so mathlib already has the unitary operators:
the submonoid {name}`unitary`, whose membership condition {lit}`star S * S = 1 ∧
S * star S = 1` is exactly 7.53(b). We write {lit}`S ∈ unitary (V →ₗ[𝕜] V)` for
"{lit}`S` is unitary" and record Axler's definition as the equivalence
{lit}`mem_unitary_iff_bijective_isometry`. -/

/-- On a finite-dimensional space an isometry is automatically bijective. -/
theorem isometry_bijective {S : V →ₗ[𝕜] V} (h : Isometry S) : Function.Bijective S :=
  ⟨h.injective, LinearMap.injective_iff_surjective.mp h.injective⟩

/-- (b) as it is spelled in mathlib: {lit}`star` on {lit}`ℒ(V)` is the adjoint. -/
theorem mem_unitary_iff_adjoint (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔
      S∗ ∘ₗ S = 1 ∧ S ∘ₗ S∗ = 1 :=
  Unitary.mem_iff

/-- Hence on {lit}`ℒ(V)` "unitary" and "isometry" coincide. -/
theorem mem_unitary_iff_isometry (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔ Isometry S := by
  rw [mem_unitary_iff_adjoint]
  constructor
  · exact fun h => (isometry_iff_adjoint_comp S).mpr h.1
  · intro hiso
    have hSS : S∗ ∘ₗ S = 1 := (isometry_iff_adjoint_comp S).mp hiso
    refine ⟨hSS, ?_⟩
    ext w
    obtain ⟨x, rfl⟩ := (isometry_bijective hiso).surjective w
    have hx : S∗ (S x) = x := by
      have := LinearMap.congr_fun hSS x
      rwa [LinearMap.comp_apply, Module.End.one_apply] at this
    rw [LinearMap.comp_apply, hx, Module.End.one_apply]

/-- Axler's definition — an *invertible* isometry — on the record. -/
theorem mem_unitary_iff_bijective_isometry (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔ Function.Bijective S ∧ Isometry S :=
  (mem_unitary_iff_isometry S).trans ⟨fun h => ⟨isometry_bijective h, h⟩, fun h => h.2⟩

/-! Square matrices as operators on {lit}`𝔽ⁿ`

Axler identifies an {lit}`n`-by-{lit}`n` matrix {lit}`Q` with the operator
{lit}`v ↦ Q v` on {lit}`𝔽ⁿ` ({name}`Matrix.toEuclideanLin`), whose matrix in the standard
basis is {lit}`Q`. These helpers make that identification; 7.52 below already uses it. -/

section MatrixOperator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- {lit}`ℳ` of the operator {lit}`v ↦ Q v` in the standard basis of {lit}`𝔽ⁿ` is
{lit}`Q` itself. -/
theorem toMatrix_toEuclideanLin (Q : Matrix n n 𝕜) :
    LinearMap.toMatrix (EuclideanSpace.basisFun n 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis (Matrix.toEuclideanLin Q) = Q := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- {lit}`Q ∈ Matrix.unitaryGroup` as an equation pair. Definitional: membership in
{name}`unitary` *is* the conjunction of the two equations ({name}`Unitary.mem_iff`), with
{lit}`star Q = Q*` the conjugate transpose. -/
theorem mem_unitaryGroup_iff_conjTranspose (Q : Matrix n n 𝕜) :
    Q ∈ Matrix.unitaryGroup n 𝕜 ↔ Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mem_iff

/-- A matrix is unitary iff the operator {lit}`v ↦ Q v` on {lit}`𝔽ⁿ` is: in the standard
(orthonormal) basis that operator has matrix {lit}`Q` and its adjoint has matrix
{lit}`Qᴴ` (7.9), so {lit}`S* S = S S* = I` reads {lit}`Qᴴ Q = Q Qᴴ = I`. -/
theorem mem_unitaryGroup_iff_toEuclideanLin (Q : Matrix n n 𝕜) :
    Q ∈ Matrix.unitaryGroup n 𝕜 ↔
      Matrix.toEuclideanLin Q ∈ unitary (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  set b := EuclideanSpace.basisFun n 𝕜
  have hM : ∀ T U : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n,
      T ∘ₗ U = 1 ↔ LinearMap.toMatrix b.toBasis b.toBasis T *
        LinearMap.toMatrix b.toBasis b.toBasis U = 1 := by
    intro T U
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_one b.toBasis]
    exact (LinearMap.toMatrix b.toBasis b.toBasis).injective.eq_iff.symm
  rw [mem_unitaryGroup_iff_conjTranspose, mem_unitary_iff_adjoint, hM, hM,
    LADR.Section_7A.toMatrix_adjoint_eq_conjTranspose b b, toMatrix_toEuclideanLin]

end MatrixOperator

/-- A list of vectors in {lit}`𝔽ᵐ` given by the columns of {lit}`M` is orthonormal
iff {lit}`Mᴴ M = I`: entry {lit}`(j, k)` of {lit}`Mᴴ M` is the inner product of columns
{lit}`j` and {lit}`k`. -/
theorem orthonormal_columns_iff {n m : Type*} [Fintype m] [DecidableEq n]
    (M : Matrix m n 𝕜) :
    Orthonormal 𝕜 (fun j => (WithLp.toLp 2 (M.col j) : EuclideanSpace 𝕜 m)) ↔
      Mᴴ * M = 1 := by
  have hinner : ∀ j k, ⟪(WithLp.toLp 2 (M.col j) : EuclideanSpace 𝕜 m),
      (WithLp.toLp 2 (M.col k) : EuclideanSpace 𝕜 m)⟫_𝕜 = (Mᴴ * M) j k := by
    intro j k
    simp [PiLp.inner_apply, Matrix.mul_apply, RCLike.inner_apply, Matrix.conjTranspose_apply,
      mul_comm]
  rw [orthonormal_iff_ite]
  constructor
  · intro h; ext j k; rw [← hinner, h j k, Matrix.one_apply]
  · intro h j k; rw [hinner, h, Matrix.one_apply]

/-! 7.52 Example: rotation of {lit}`ℝ²`

The matrix {lit}`((cos θ, -sin θ), (sin θ, cos θ))` has orthonormal columns, so the
associated operator on {lit}`ℝ²` is an isometry by 7.49 (e) ⟹ (a), hence unitary. We record
this as membership of the rotation matrix in mathlib's {name}`Matrix.unitaryGroup`. -/

noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

@[avoiding Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
theorem rotationMatrix_mem_unitaryGroup (θ : ℝ) :
    rotationMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [mem_unitaryGroup_iff_toEuclideanLin, mem_unitary_iff_isometry]
  -- 7.49 (e) ⟹ (a) in the standard basis, whose matrix is the rotation matrix
  refine ((tfae_isometry b b _).out 5 1).mp ?_
  rw [toMatrix_toEuclideanLin, orthonormal_columns_iff]
  -- the two columns are orthonormal
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    linarith [Real.sin_sq_add_cos_sq θ, Real.cos_sq_add_sin_sq θ]

/-! 7.53 Characterizations of unitary operators

For {lit}`S ∈ ℒ(V)` with orthonormal basis {lit}`e`, the following are equivalent:
(a) {lit}`S` unitary; (b) {lit}`S* S = S S* = I`; (c) {lit}`S` invertible with
{lit}`S⁻¹ = S*`; (d) {lit}`S e₁, …, S eₙ` is an orthonormal basis; (e) the rows of
{lit}`ℳ(S, e)` are orthonormal; (f) {lit}`S*` is unitary.

Conditions (a) and (b) are the same statement in mathlib: membership in
{name}`unitary` *is* {lit}`S* S = S S* = I` ({lit}`mem_unitary_iff_adjoint`, above).
Axler's (a) ⟹ (b) argument ({lit}`S* S = I` by 7.49, then multiply by {lit}`S⁻¹`) is the
proof of {lit}`mem_unitary_iff_isometry`. Statement (c) is the reading of (b) as
"{lit}`S*` is the two-sided inverse", spelled with {name}`Ring.inverse` on the ring
{lit}`ℒ(V)`. In (d) the orthonormal list {lit}`S e₁, …, S eₙ` is indexed by the basis index
type, so being orthonormal already makes it a basis. The TFAE below is Axler's cycle
(a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (f) ⟹ (a), each step through 7.49; for (e) the rows of
{lit}`ℳ(S, e)` are the complex conjugates of the columns of {lit}`ℳ(S*, e) = ℳ(S, e)ᴴ` (7.9),
and (f) ⟹ (a) applies (a) ⟹ (f) to {lit}`S*`. -/

/-- (c): for a unitary operator, {lit}`S*` is a two-sided inverse of {lit}`S`. -/
theorem mem_unitary_inverse {S : V →ₗ[𝕜] V} (h : S ∈ unitary (V →ₗ[𝕜] V)) :
    S∗ ∘ₗ S = 1 ∧ S ∘ₗ S∗ = 1 :=
  (mem_unitary_iff_adjoint S).mp h

/-- (a) ⟺ (d). -/
theorem mem_unitary_iff_orthonormal_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔ Orthonormal 𝕜 (fun i => S (b i)) :=
  (mem_unitary_iff_isometry S).trans (isometry_iff_orthonormal_image b S)

/-- (a) ⟹ (f), along Axler's chain: a unitary {lit}`S` has {lit}`(S*)* S* = S S* = I`,
so {lit}`S*` is an isometry by 7.49 (b) ⟹ (a), hence unitary. -/
theorem adjoint_mem_unitary {S : V →ₗ[𝕜] V} (h : S ∈ unitary (V →ₗ[𝕜] V)) :
    S∗ ∈ unitary (V →ₗ[𝕜] V) := by
  rw [mem_unitary_iff_isometry, isometry_iff_adjoint_comp, LinearMap.adjoint_adjoint]
  exact ((mem_unitary_iff_adjoint S).mp h).2

/-- (a) ⟺ (f): {lit}`S` is unitary iff {lit}`S*` is unitary. Backward is Axler's
"apply (a) ⟹ (f) to {lit}`S*`", using {lit}`(S*)* = S`. -/
@[avoiding Unitary.star_mem_iff, Unitary.star_mem]
theorem mem_unitary_adjoint_iff (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔ S∗ ∈ unitary (V →ₗ[𝕜] V) :=
  ⟨adjoint_mem_unitary, fun h => by simpa only [LinearMap.adjoint_adjoint] using adjoint_mem_unitary h⟩

/-- (b) ⟺ (c): the two-sided-inverse reading of {lit}`S* S = S S* = I`. -/
theorem adjoint_comp_iff_isUnit (S : V →ₗ[𝕜] V) :
    (S∗ ∘ₗ S = 1 ∧ S ∘ₗ S∗ = 1) ↔
      (IsUnit S ∧ Ring.inverse S = S∗) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨S, S∗, h2, h1⟩, rfl⟩,
      Ring.inverse_unit ⟨S, S∗, h2, h1⟩⟩
  · rintro ⟨hu, hinv⟩
    exact ⟨by rw [← hinv]; exact Ring.inverse_mul_cancel S hu,
      by rw [← hinv]; exact Ring.mul_inverse_cancel S hu⟩

/-- Dually, the rows of {lit}`M` are orthonormal iff {lit}`M Mᴴ = I`. -/
theorem orthonormal_rows_iff {n m : Type*} [Fintype n] [DecidableEq m]
    (M : Matrix m n 𝕜) :
    Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (M.row i) : EuclideanSpace 𝕜 n)) ↔
      M * Mᴴ = 1 := by
  have hinner : ∀ i i', ⟪(WithLp.toLp 2 (M.row i) : EuclideanSpace 𝕜 n),
      (WithLp.toLp 2 (M.row i') : EuclideanSpace 𝕜 n)⟫_𝕜 = (M * Mᴴ) i' i := by
    intro i i'
    simp [PiLp.inner_apply, Matrix.mul_apply, RCLike.inner_apply, Matrix.conjTranspose_apply]
  rw [orthonormal_iff_ite]
  constructor
  · intro h; ext i i'
    rw [← hinner i' i, h i' i, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  · intro h i i'
    rw [hinner, h, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

/-- The rows of {lit}`ℳ(S, e)` are the complex conjugates of the columns of
{lit}`ℳ(S*, e) = ℳ(S, e)ᴴ` (7.9), so one list is orthonormal iff the other is. -/
theorem orthonormal_rows_iff_orthonormal_columns_adjoint {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] V) :
    (Orthonormal 𝕜 fun i =>
        (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis e.toBasis S).row i) :
          EuclideanSpace 𝕜 ι)) ↔
      (Orthonormal 𝕜 fun j =>
        (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis e.toBasis S∗).col j) :
          EuclideanSpace 𝕜 ι)) := by
  rw [orthonormal_columns_iff, orthonormal_rows_iff,
    LADR.Section_7A.toMatrix_adjoint_eq_conjTranspose e e, Matrix.conjTranspose_conjTranspose]

/-- 7.53 in full: all six conditions of the book, as one {name}`List.TFAE`, proved by
Axler's cycle (a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (f) ⟹ (a). -/
@[avoiding Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff', Unitary.star_mem_iff,
  Unitary.star_mem]
theorem tfae_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] V) :
    [S ∈ unitary (V →ₗ[𝕜] V),
      S∗ ∘ₗ S = 1 ∧ S ∘ₗ S∗ = 1,
      IsUnit S ∧ Ring.inverse S = S∗,
      (Orthonormal 𝕜 fun i => S (e i)),
      (Orthonormal 𝕜 fun i =>
        (WithLp.toLp 2 ((LinearMap.toMatrix e.toBasis e.toBasis S).row i) :
          EuclideanSpace 𝕜 ι)),
      S∗ ∈ unitary (V →ₗ[𝕜] V)].TFAE := by
  -- (a) ⟹ (b): `S* S = I` by 7.49, then multiply by `S⁻¹` (`mem_unitary_iff_isometry`)
  tfae_have 1 → 2 := (mem_unitary_iff_adjoint S).mp
  -- (b) ⟹ (c): the definitions of invertible and inverse
  tfae_have 2 → 3 := (adjoint_comp_iff_isUnit S).mp
  -- (c) ⟹ (d): `S* S = S⁻¹ S = I`, so `S e₁, …, S eₙ` is orthonormal by 7.49 (b) ⟹ (d)
  tfae_have 3 → 4 := fun ⟨hu, hinv⟩ =>
    ((tfae_isometry e e S).out 2 4).mp (by rw [← hinv]; exact Ring.inverse_mul_cancel S hu)
  -- (d) ⟹ (e): `S` is unitary by 7.49 (d) ⟹ (a), so `(S*)* S* = S S* = I` by (a) ⟹ (b);
  -- thus `S*` is an isometry (7.49 (b) ⟹ (a)) and the columns of `ℳ(S*)` are orthonormal
  -- (7.49 (a) ⟹ (e)); these are the conjugates of the rows of `ℳ(S)`.
  tfae_have 4 → 5 := fun h => by
    have hS : S ∈ unitary (V →ₗ[𝕜] V) :=
      (mem_unitary_iff_isometry S).mpr (((tfae_isometry e e S).out 4 1).mp h)
    have hS' : Isometry S∗ := by
      rw [isometry_iff_adjoint_comp, LinearMap.adjoint_adjoint]
      exact ((mem_unitary_iff_adjoint S).mp hS).2
    exact (orthonormal_rows_iff_orthonormal_columns_adjoint e S).mpr
      (((tfae_isometry e e S∗).out 1 5).mp hS')
  -- (e) ⟹ (f): the columns of `ℳ(S*)` are orthonormal, so `S*` is an isometry by
  -- 7.49 (e) ⟹ (a)
  tfae_have 5 → 6 := fun h => (mem_unitary_iff_isometry S∗).mpr
    (((tfae_isometry e e S∗).out 5 1).mp
      ((orthonormal_rows_iff_orthonormal_columns_adjoint e S).mp h))
  -- (f) ⟹ (a): apply (a) ⟹ (f) to `S*`
  tfae_have 6 → 1 := (mem_unitary_adjoint_iff S).mpr
  tfae_finish

/-! 7.54 Eigenvalues of unitary operators have absolute value 1.

If {lit}`S v = λ v` with {lit}`v ≠ 0`, then
{lit}`|λ| ‖v‖ = ‖λ v‖ = ‖S v‖ = ‖v‖`, so {lit}`|λ| = 1`. Only the isometry half of
unitarity is used, so we state it for {lit}`Isometry S` — which drops the
finite-dimensionality hypothesis, and by {lit}`mem_unitary_iff_isometry` is
unitarity when {lit}`V` is finite-dimensional. -/

omit [FiniteDimensional 𝕜 V] in
theorem unitary_eigenvalue_abs_one {S : V →ₗ[𝕜] V} (h : Isometry S) {μ : 𝕜}
    (hμ : HasEigenvalue S μ) : ‖μ‖ = 1 := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hmem : S v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  have hn : ‖v‖ = ‖μ‖ * ‖v‖ := by
    have hsv : ‖S v‖ = ‖μ‖ * ‖v‖ := by rw [hmem, norm_smul]
    rw [← hsv, isometry_norm_map h v]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖μ‖ * ‖v‖ = 1 * ‖v‖ := by rw [one_mul]; linarith [hn]
  exact mul_right_cancel₀ (ne_of_gt hvpos) h1

/-! 7.55 Description of unitary operators on complex inner product spaces.

Over {lit}`ℂ`, {lit}`S` is unitary iff there is an orthonormal basis of eigenvectors
whose eigenvalues all have absolute value 1. Forward: a unitary operator is normal
({lit}`S* S = S S* = I`), so the complex spectral theorem
({module -checked}`LinearAlgebraDoneRightLean.Section_7B`) supplies an orthonormal
eigenbasis, and 7.54 gives {lit}`|λ| = 1`. Backward: such a basis makes
{lit}`S e₁, …, S eₙ` orthonormal, so {lit}`S` is an isometry, hence unitary. -/

theorem unitary_iff_orthonormal_eigenbasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : E →ₗ[ℂ] E) :
    S ∈ unitary (E →ₗ[ℂ] E) ↔ ∃ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ E),
      ∀ i, ∃ μ : ℂ, S (e i) = μ • e i ∧ ‖μ‖ = 1 := by
  constructor
  · intro hS
    obtain ⟨h1, h2⟩ := (mem_unitary_iff_adjoint S).mp hS
    have hnorm : IsStarNormal S :=
      (LADR.Section_7A.normal_iff_comp S).mpr (by rw [h1, h2])
    obtain ⟨n, e, he⟩ := LADR.Section_7B.complex_spectral S hnorm
    refine ⟨n, e, fun i => ⟨⟪e i, S (e i)⟫_ℂ, he i, ?_⟩⟩
    -- every eigenvalue of `S` has absolute value 1 (7.54)
    refine unitary_eigenvalue_abs_one ((mem_unitary_iff_isometry S).mp hS)
      (Module.End.hasEigenvalue_of_hasEigenvector (x := e i) ?_)
    exact Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (he i),
      e.orthonormal.ne_zero i⟩
  · -- `S e₁, …, S eₙ` is orthonormal, so `S` is unitary by 7.53 (d) ⟹ (a)
    rintro ⟨n, e, he⟩
    have horth : Orthonormal ℂ (fun i => S (e i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rcases eq_or_ne i j with hEq | hNe
      · subst hEq
        obtain ⟨μi, hi, hni⟩ := he i
        have he1 : ⟪e i, e i⟫_ℂ = 1 := by
          rw [(orthonormal_iff_ite.mp e.orthonormal) i i, ite_eq_left rfl]
        rw [hi, inner_smul_left, inner_smul_right, he1, mul_one, RCLike.conj_mul, hni, ite_eq_left rfl]
        norm_num
      · obtain ⟨μi, hi, hni⟩ := he i
        obtain ⟨μj, hj, hnj⟩ := he j
        rw [hi, hj, inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp e.orthonormal) i j]
        simp only [ite_eq_right hNe, mul_zero]
    exact ((tfae_mem_unitary e S).out 4 1).mp horth

/-! # QR Factorization -/

/-! 7.56 Definition: unitary matrix

An {lit}`n`-by-{lit}`n` matrix is *unitary* if its columns form an orthonormal list
in {lit}`𝔽ⁿ`. Equivalently (Euclidean inner product of columns {lit}`k, r` equals
{lit}`(Q* Q)ₖᵣ`), {lit}`Q* Q = I`, which is the membership condition of mathlib's
{name}`Matrix.unitaryGroup` — the spelling we use for "{lit}`Q` is unitary". -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! 7.57 Characterizations of unitary matrices

For a square matrix {lit}`Q`: (a) the columns of {lit}`Q` are orthonormal, i.e.
{lit}`Q` is unitary; (b) the rows are orthonormal; (c) {lit}`‖Q v‖ = ‖v‖` for all
{lit}`v ∈ 𝔽ⁿ`; (d) {lit}`Q* Q = Q Q* = I`, i.e. {lit}`Q ∈ Matrix.unitaryGroup`.

Axler states this result but leaves its proof to Exercise 17 ("whose proof will be left as
an exercise for the reader"). We prove it outright, because it is the operator results
read in the standard basis of {lit}`𝔽ⁿ`, where the operator {lit}`v ↦ Q v`
({name}`Matrix.toEuclideanLin`) has matrix {lit}`Q`: (c) ⟺ (a) is 7.49 (a) ⟺ (e);
(c) ⟺ (d) is "isometry = unitary" on {lit}`𝔽ⁿ` (7.51) together with 7.9; and
(d) ⟺ (b) is 7.53 (a) ⟺ (e). -/

/-- 7.57, following the book: apply 7.49 and 7.53 to the operator {lit}`v ↦ Q v`,
whose matrix in the standard basis is {lit}`Q`. -/
@[avoiding Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
theorem tfae_mem_unitaryGroup (Q : Matrix n n 𝕜) :
    [(Orthonormal 𝕜 fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 n)),
      (Orthonormal 𝕜 fun i => (WithLp.toLp 2 (Q.row i) : EuclideanSpace 𝕜 n)),
      Isometry (Matrix.toEuclideanLin Q),
      Q ∈ Matrix.unitaryGroup n 𝕜].TFAE := by
  set b := EuclideanSpace.basisFun n 𝕜
  -- (c) ⟺ (a): 7.49 (a) ⟺ (e) in the standard basis
  tfae_have 3 ↔ 1 := by
    rw [isometry_iff_orthonormal_image b (Matrix.toEuclideanLin Q),
      orthonormal_image_iff_orthonormal_columns b b (Matrix.toEuclideanLin Q),
      toMatrix_toEuclideanLin]
  -- (c) ⟺ (d): on 𝔽ⁿ an isometry is the same as a unitary operator (7.51)
  tfae_have 3 ↔ 4 := by
    rw [mem_unitaryGroup_iff_toEuclideanLin, mem_unitary_iff_isometry]
  -- (d) ⟺ (b): 7.53 (a) ⟺ (e) in the standard basis
  tfae_have 4 ↔ 2 := by
    have h := (tfae_mem_unitary b (Matrix.toEuclideanLin Q)).out 1 5
    rw [toMatrix_toEuclideanLin] at h
    rw [mem_unitaryGroup_iff_toEuclideanLin]
    exact h
  tfae_finish

/-! 7.58 QR factorization

If {lit}`A` is a square matrix with linearly independent columns, then
{lit}`A = QR` with {lit}`Q` unitary and {lit}`R` upper triangular with positive
diagonal. Following Axler, the construction is Gram–Schmidt applied to the columns
of {lit}`A`: with {lit}`e` the resulting orthonormal basis (packaged as mathlib's
{name}`InnerProductSpace.gramSchmidtOrthonormalBasis`), take {lit}`Q` to have
columns {lit}`eⱼ` and {lit}`Rⱼₖ = ⟨vₖ, eⱼ⟩`. Then {lit}`A = QR` (orthonormal
expansion of each column, 6.30(a)), {lit}`Q` is unitary (its columns are orthonormal),
{lit}`R` is upper triangular because {lit}`span(v₁, …, vₖ) = span(e₁, …, eₖ)` (7.59) is
orthogonal to {lit}`eⱼ` for {lit}`j > k`, and the diagonal {lit}`Rₖₖ = ⟨vₖ, eₖ⟩` is a
positive real (Exercise 6B.9).
*Uniqueness* ({lit}`QR_unique` below) is Axler's argument: in any QR factorization the
columns of the unitary factor satisfy the conditions of Exercise 6B.10, so they are the
Gram–Schmidt list. -/

/-- The columns of {lit}`A`, as vectors of {lit}`𝔽ⁿ` with the Euclidean inner product. -/
theorem linearIndependent_toLp_col {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : LinearIndependent 𝕜 A.col) :
    LinearIndependent 𝕜 fun i => (WithLp.toLp 2 (A.col i) : EuclideanSpace 𝕜 (Fin N)) :=
  hA.map' (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.injective)

/-- Column {lit}`k` of {lit}`QR` is the linear combination of the columns of {lit}`Q` with
coefficients from column {lit}`k` of {lit}`R` (3.51(a)). -/
theorem col_mul_eq_sum {N : ℕ} (Q R : Matrix (Fin N) (Fin N) 𝕜) (k : Fin N) :
    (WithLp.toLp 2 ((Q * R).col k) : EuclideanSpace 𝕜 (Fin N)) =
      ∑ j, R j k • (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N)) := by
  ext i
  simp [Matrix.mul_apply, mul_comm]

/-- 7.58 QR factorization (existence). A square matrix with linearly independent
columns factors as {lit}`A = QR` with {lit}`Q` unitary, {lit}`R` upper triangular,
and the diagonal of {lit}`R` a positive real. -/
@[avoiding InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular,
  Matrix.mem_unitaryGroup_iff']
theorem QR_factorization {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜)
    (hA : LinearIndependent 𝕜 A.col) :
    ∃ Q R : Matrix (Fin N) (Fin N) 𝕜, Q ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
      R.BlockTriangular id ∧ (∀ i, 0 < R i i) ∧ A = Q * R := by
  classical
  -- the columns `v₁, …, vₙ` of `A`, as vectors of `𝔽ⁿ`
  set v : Fin N → EuclideanSpace 𝕜 (Fin N) := fun k => WithLp.toLp 2 (A.col k)
  have hv : LinearIndependent 𝕜 v := linearIndependent_toLp_col hA
  -- Gram–Schmidt (6.32) turns them into an orthonormal basis `e₁, …, eₙ` of `𝔽ⁿ`
  have h : finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = Fintype.card (Fin N) := by simp
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  have hei : ∀ l, e l = InnerProductSpace.gramSchmidtNormed 𝕜 v l := fun l =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_apply h
      ((LADR.Section_6B.gram_schmidt_orthonormal hv).ne_zero l)
  -- `Q` has columns `e₁, …, eₙ`, and `Rⱼₖ = ⟨vₖ, eⱼ⟩`
  set Q : Matrix (Fin N) (Fin N) 𝕜 := Matrix.of fun i j => e j i
  set R : Matrix (Fin N) (Fin N) 𝕜 := Matrix.of fun j k => ⟪e j, v k⟫_𝕜
  have hQ : ∀ j, (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N)) = e j := fun j => by
    ext i; simp [Q]
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · -- `Q` is unitary: its columns are orthonormal (7.57)
    exact ((tfae_mem_unitaryGroup Q).out 1 4).mp (by simpa only [hQ] using e.orthonormal)
  · -- `R` is upper triangular: for `j > k`, `eⱼ` is orthogonal to
    -- `span(e₁, …, eₖ) = span(v₁, …, vₖ)` (7.59), which contains `vₖ`
    intro j k hkj
    have hmem : v k ∈ Submodule.span 𝕜 (e '' Set.Iic k) := by
      rw [show ⇑e = _ from funext hei, LADR.Section_6B.span_gramSchmidtNormed_initial]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
    refine (Submodule.mem_orthogonal_singleton_iff_inner_right).mp
      ((Submodule.span_le.mpr ?_) hmem)
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (e.orthonormal.2 (lt_of_le_of_lt (Set.mem_Iic.mp hl) hkj).ne)
  · -- the diagonal `⟨vₖ, eₖ⟩` is positive (Exercise 6B.9)
    exact fun k => by
      simpa only [R, Matrix.of_apply, hei k] using LADR.Section_6B.exercise_6B_9 v hv k
  · -- column `k` of `QR` is `⟨vₖ, e₁⟩e₁ + ⋯ + ⟨vₖ, eₙ⟩eₙ` (3.51(a)), which is `vₖ` (6.30(a))
    have hcol : ∀ k, v k = WithLp.toLp 2 ((Q * R).col k) := fun k => by
      simp only [col_mul_eq_sum, hQ]
      exact LADR.Section_6B.orthonormalBasis_repr e (v k)
    ext i k
    exact congrArg (fun x : EuclideanSpace 𝕜 (Fin N) => x i) (hcol k)

/-- If {lit}`R` is upper triangular with nonzero diagonal, the columns {lit}`q₁, …, qₙ` of
{lit}`Q` and the columns {lit}`v₁, …, vₙ` of {lit}`QR` have the same initial spans:
{lit}`vₖ = R₁ₖq₁ + ⋯ + Rₖₖqₖ`, and conversely {lit}`qₖ` is recovered from {lit}`vₖ` and
{lit}`q₁, …, qₖ₋₁` because {lit}`Rₖₖ ≠ 0`. -/
theorem span_cols_eq_of_upperTriangular {N : ℕ} (Q R : Matrix (Fin N) (Fin N) 𝕜)
    (hRt : R.BlockTriangular id) (hRd : ∀ i, 0 < R i i) (k : Fin N) :
    Submodule.span 𝕜 ((fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N))) ''
        {i | i ≤ k}) =
      Submodule.span 𝕜 ((fun j => (WithLp.toLp 2 ((Q * R).col j) : EuclideanSpace 𝕜 (Fin N))) ''
        {i | i ≤ k}) := by
  set q := fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N)) with hq
  set f := fun j => (WithLp.toLp 2 ((Q * R).col j) : EuclideanSpace 𝕜 (Fin N)) with hf
  -- fᵢ = ∑_{j ≤ i} R j i • q j
  have hfi : ∀ i, f i = ∑ j ∈ Finset.Iic i, R j i • q j := by
    intro i
    show WithLp.toLp 2 ((Q * R).col i) = _
    rw [col_mul_eq_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    rw [Finset.mem_Iic, not_le] at hj
    rw [hRt hj, zero_smul]
  have hRne : ∀ i, R i i ≠ 0 := fun i => (hRd i).ne'
  apply le_antisymm
  · -- qₖ = (R k k)⁻¹ (fₖ − ∑_{j<k} R j k qⱼ), by strong induction
    have hmem : ∀ k, q k ∈ Submodule.span 𝕜 (f '' {i | i ≤ k}) := by
      intro k
      induction k using WellFoundedLT.induction with | ind k ih
      have hsplit : f k = R k k • q k + ∑ j ∈ Finset.Iio k, R j k • q j := by
        rw [hfi, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
      have hqk : q k = (R k k)⁻¹ • (f k - ∑ j ∈ Finset.Iio k, R j k • q j) := by
        rw [hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (hRne k), one_smul]
      rw [hqk]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨k, Set.mem_ofPred.mpr le_rfl, rfl⟩)
        (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_))
      have hjk : j < k := Finset.mem_Iio.mp hj
      exact Submodule.span_mono (Set.image_mono fun i (hi : i ≤ j) => le_trans hi hjk.le) (ih j hjk)
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.span_mono (Set.image_mono fun l (hl : l ≤ i) => le_trans hl hi) (hmem i)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, hfi]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, le_trans (Finset.mem_Iic.mp hj) hi, rfl⟩)
/-- The key step of Axler's uniqueness proof in 7.58: in any QR factorization of {lit}`A`,
the columns {lit}`q₁, …, qₙ` of {lit}`Q` satisfy {lit}`span(v₁, …, vₖ) = span(q₁, …, qₖ)`
and {lit}`⟨vₖ, qₖ⟩ = Rₖₖ > 0`, so by Exercise 6B.10 they are the Gram–Schmidt list of the
columns {lit}`v₁, …, vₙ` of {lit}`A`. -/
theorem cols_eq_gramSchmidtNormed {N : ℕ} (A Q R : Matrix (Fin N) (Fin N) 𝕜)
    (hA : LinearIndependent 𝕜 A.col)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hRt : R.BlockTriangular id)
    (hRd : ∀ i, 0 < R i i) (hAQR : A = Q * R) :
    (fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N))) =
      InnerProductSpace.gramSchmidtNormed 𝕜
        (fun j => (WithLp.toLp 2 (A.col j) : EuclideanSpace 𝕜 (Fin N))) := by
  have hf := linearIndependent_toLp_col hA
  subst hAQR
  have horth : Orthonormal 𝕜 fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 (Fin N)) :=
    ((tfae_mem_unitaryGroup Q).out 4 1).mp hQ
  refine LADR.Section_6B.exercise_6B_10 _ hf _ horth (fun k => ?_)
    (span_cols_eq_of_upperTriangular Q R hRt hRd)
  -- ⟨vₖ, qₖ⟩ = Rₖₖ > 0, since vₖ = ∑ⱼ Rⱼₖ qⱼ
  rw [col_mul_eq_sum, horth.inner_right_fintype]
  exact hRd k

/-- 7.58 QR factorization (uniqueness). Following Axler: the columns of both unitary
factors are the Gram–Schmidt list of the columns of {lit}`A`
({name}`cols_eq_gramSchmidtNormed`), so {lit}`Q₁ = Q₂`, and then
{lit}`R₁ = Q₁* A = Q₂* A = R₂`. -/
@[avoiding Matrix.blockTriangular_inv_of_blockTriangular, Matrix.det_of_isUpperTriangular]
theorem QR_unique {N : ℕ} (A Q₁ R₁ Q₂ R₂ : Matrix (Fin N) (Fin N) 𝕜)
    (hA : LinearIndependent 𝕜 A.col)
    (hQ₁ : Q₁ ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hR₁t : R₁.BlockTriangular id)
    (hR₁d : ∀ i, 0 < R₁ i i) (hA₁ : A = Q₁ * R₁)
    (hQ₂ : Q₂ ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hR₂t : R₂.BlockTriangular id)
    (hR₂d : ∀ i, 0 < R₂ i i) (hA₂ : A = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have h := (cols_eq_gramSchmidtNormed A Q₁ R₁ hA hQ₁ hR₁t hR₁d hA₁).trans
    (cols_eq_gramSchmidtNormed A Q₂ R₂ hA hQ₂ hR₂t hR₂d hA₂).symm
  have hQ : Q₁ = Q₂ := by
    ext i j
    simpa using congrArg (fun g => g j i) h
  refine ⟨hQ, ?_⟩
  have hR : ∀ Q R : Matrix (Fin N) (Fin N) 𝕜, Q ∈ Matrix.unitaryGroup (Fin N) 𝕜 →
      A = Q * R → R = Qᴴ * A := fun Q R hQ h => by
    rw [h, ← Matrix.mul_assoc, ((mem_unitaryGroup_iff_conjTranspose Q).mp hQ).1, Matrix.one_mul]
  rw [hR Q₁ R₁ hQ₁ hA₁, hR Q₂ R₂ hQ₂ hA₂, hQ]


/-- 7.58 QR factorization, existence and uniqueness in one statement: a square matrix
with linearly independent columns has a *unique* pair {lit}`(Q, R)` with {lit}`Q`
unitary, {lit}`R` upper triangular with positive real diagonal, and {lit}`A = QR`.
This is {name}`QR_factorization` and {name}`QR_unique` packaged as an {lit}`∃!`. -/
theorem QR_factorization_existsUnique {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜)
    (hA : LinearIndependent 𝕜 A.col) :
    ∃! QR : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜,
      QR.1 ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
        QR.2.BlockTriangular id ∧ (∀ i, 0 < QR.2 i i) ∧ A = QR.1 * QR.2 := by
  obtain ⟨Q, R, hQ, hRt, hRd, hAQR⟩ := QR_factorization A hA
  refine ⟨(Q, R), ⟨hQ, hRt, hRd, hAQR⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨hQ', hR't, hR'd, hAQR'⟩
  obtain ⟨hQeq, hReq⟩ := QR_unique A Q' R' Q R hA hQ' hR't hR'd hAQR' hQ hRt hRd hAQR
  simp only [Prod.mk.injEq]
  exact ⟨hQeq, hReq⟩

/-! 7.60 Example: QR factorization of a 3-by-3 matrix

Axler runs the construction in the proof of 7.58 on
{lit}`A = !![1,2,1; 0,1,-4; 0,3,2]`. Gram–Schmidt applied to the columns
{lit}`v₁ = (1,0,0)`, {lit}`v₂ = (2,1,3)`, {lit}`v₃ = (1,−4,2)` produces the
orthonormal list {lit}`e₁ = (1,0,0)`, {lit}`e₂ = (0,1/√10,3/√10)`,
{lit}`e₃ = (0,−3/√10,1/√10)`; then {lit}`Q` has columns {lit}`e₁, e₂, e₃` and
{lit}`Rⱼₖ = ⟨vₖ, eⱼ⟩`. -/

/-- The matrix {lit}`A` of Example 7.60. -/
def A_7_60 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 1; 0, 1, -4; 0, 3, 2]

/-- The unitary factor {lit}`Q` of Example 7.60: its columns are the Gram–Schmidt
orthonormalization {lit}`e₁, e₂, e₃` of the columns of {lit}`A`. -/
noncomputable def Q_7_60 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 1 / Real.sqrt 10, -3 / Real.sqrt 10;
     0, 3 / Real.sqrt 10, 1 / Real.sqrt 10]

/-- The upper-triangular factor {lit}`R` of Example 7.60, with
{lit}`Rⱼₖ = ⟨vₖ, eⱼ⟩`. -/
noncomputable def R_7_60 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1;
     0, Real.sqrt 10, Real.sqrt 10 / 5;
     0, 0, 7 * Real.sqrt 10 / 5]

/-- 7.60: {lit}`A = QR` really is a QR factorization — {lit}`Q` is unitary and
{lit}`R` is upper triangular with only positive numbers on its diagonal. By
{lit}`QR_unique` it is the only one. -/
theorem QR_7_60 :
    Q_7_60 ∈ Matrix.unitaryGroup (Fin 3) ℝ ∧
      R_7_60.BlockTriangular id ∧ (∀ i, 0 < R_7_60 i i) ∧
      A_7_60 = Q_7_60 * R_7_60 := by
  have hs : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the columns of `Q` are orthonormal, so `Q` is unitary (7.57)
    refine ((tfae_mem_unitaryGroup _).out 1 4).mp ((orthonormal_columns_iff _).mpr ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_7_60, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> linarith [hs2]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd h (by decide)
        | simp [R_7_60]
  · intro i
    fin_cases i <;> simp [R_7_60, hs]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_7_60, Q_7_60, R_7_60, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> linarith [hs2]

/-! # Cholesky Factorization -/

end Matrices

/-! 7.61 Positive invertible operator

A self-adjoint {lit}`T ∈ ℒ(V)` is a positive invertible operator iff
{lit}`⟨T v, v⟩ > 0` for every nonzero {lit}`v`. We write "invertible" as "injective",
which on a finite-dimensional space is the same thing (3.65).

Axler's proof: if {lit}`T` is positive and invertible and {lit}`v ≠ 0`, then
{lit}`T v ≠ 0`, so {lit}`⟨T v, v⟩ ≠ 0` by 7.43, and it is {lit}`≥ 0` because {lit}`T` is
positive. Conversely, {lit}`⟨T v, v⟩ > 0` for {lit}`v ≠ 0` makes {lit}`T` positive and
forces {lit}`T v ≠ 0`, so {lit}`T` is injective. -/

theorem positive_invertible_iff {T : V →ₗ[𝕜] V} (hT : T.IsSymmetric) :
    (T.IsPositive ∧ Function.Injective T) ↔ ∀ v : V, v ≠ 0 → 0 < ⟪T v, v⟫_𝕜 := by
  constructor
  · rintro ⟨hpos, hinj⟩ v hv
    have hTv : T v ≠ 0 := fun h => hv (hinj (h.trans (map_zero T).symm))
    have hne : ⟪T v, v⟫_𝕜 ≠ 0 := fun h => hTv
      (LADR.Section_7C.apply_eq_zero_of_isPositive_of_inner_eq_zero hpos h)
    exact lt_of_le_of_ne (hpos.inner_nonneg_left v) (Ne.symm hne)
  · intro h
    refine ⟨⟨hT, fun v => ?_⟩, ?_⟩
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (RCLike.pos_iff.mp (h v hv)).1.le
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv0
      have := h v hv0
      rw [hv, inner_zero_left] at this
      exact lt_irrefl 0 this

/-! 7.62 Definition: positive definite matrix

A matrix {lit}`B ∈ 𝔽ⁿ'ⁿ` is *positive definite* if {lit}`B* = B` and
{lit}`⟨B x, x⟩ > 0` for every nonzero {lit}`x ∈ 𝔽ⁿ` (Euclidean inner product).

This is mathlib's {name}`Matrix.PosDef`: {lit}`B.IsHermitian` (i.e. {lit}`Bᴴ = B`)
together with {lit}`0 < xᴴ B x` for {lit}`x ≠ 0`, where the quadratic form is written
with the Euclidean dot product ({name}`Matrix.posDef_iff_dotProduct_mulVec`) and
{lit}`0 < ·` is the {lit}`ComplexOrder` order on {lit}`𝕜`, i.e. "positive real"
({name}`RCLike.pos_iff`). Axler's {lit}`⟨B x, x⟩` and mathlib's
{lit}`xᴴ B x = ⟨x, B x⟩` are complex conjugates of each other, so they are positive
together. -/

/-- Definition 7.62 in operator language: {lit}`B` is positive definite iff the operator
{lit}`x ↦ B x` on {lit}`𝔽ⁿ` is self-adjoint with {lit}`⟨B x, x⟩ > 0` for {lit}`x ≠ 0`. -/
theorem posDef_iff_toEuclideanLin {N : ℕ} (B : Matrix (Fin N) (Fin N) 𝕜) :
    B.PosDef ↔ B.toEuclideanLin.IsSymmetric ∧
      ∀ x : EuclideanSpace 𝕜 (Fin N), x ≠ 0 → 0 < ⟪B.toEuclideanLin x, x⟫_𝕜 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, ← Matrix.isSymmetric_toEuclideanLin_iff]
  refine and_congr_right fun hsym => ?_
  -- ⟨B x, x⟩ = ⟨x, B x⟩ = xᴴ B x, and it is real
  have hq : ∀ x : EuclideanSpace 𝕜 (Fin N),
      ⟪B.toEuclideanLin x, x⟫_𝕜 = ∑ i, conj (WithLp.ofLp x i) * (B *ᵥ WithLp.ofLp x) i := by
    intro x
    rw [← LADR.Section_7C.conj_dotProduct, hsym]
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.toLpLin_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h x hx
    have := h (x := WithLp.ofLp x) (fun h0 => hx (by simpa using congrArg (WithLp.toLp 2) h0))
    rw [LADR.Section_7C.conj_dotProduct] at this
    rw [hq]
    exact this
  · intro h x hx
    have h1 := h (WithLp.toLp 2 x) (fun h0 => hx (by simpa using congrArg WithLp.ofLp h0))
    rw [hq, WithLp.ofLp_toLp] at h1
    rw [LADR.Section_7C.conj_dotProduct]
    exact h1

/-- A positive definite matrix is invertible: by 7.61 the operator {lit}`x ↦ B x` is
injective. -/
theorem PosDef.mulVec_injective {N : ℕ} {B : Matrix (Fin N) (Fin N) 𝕜} (hB : B.PosDef) :
    Function.Injective B.mulVec := by
  obtain ⟨hsym, hpos⟩ := (posDef_iff_toEuclideanLin B).mp hB
  have h := ((positive_invertible_iff hsym).mpr hpos).2
  intro x y hxy
  have := @h (WithLp.toLp 2 x) (WithLp.toLp 2 y) (by simp [Matrix.toLpLin_apply, hxy])
  simpa using congrArg WithLp.ofLp this

/-- 7.63 Cholesky factorization (existence). Every positive definite matrix {lit}`B`
factors as {lit}`B = Rᴴ * R` with {lit}`R` upper triangular and positive real diagonal.
Following Axler: {lit}`B` is a positive invertible operator (7.61), so its positive square
root supplies an invertible {lit}`A` with {lit}`Aᴴ * A = B` (7.38); a QR factorization
{lit}`A = Q * R` (7.58) then gives `B = Rᴴ * Qᴴ * Q * R = Rᴴ * R`. -/
@[avoiding Matrix.isPositive_toEuclideanLin_iff, Matrix.PosDef.isUnit]
theorem cholesky_factorization {N : ℕ} (B : Matrix (Fin N) (Fin N) 𝕜)
    (hB : B.PosDef) :
    ∃ R : Matrix (Fin N) (Fin N) 𝕜, R.BlockTriangular id ∧
      (∀ i, 0 < R i i) ∧ B = Rᴴ * R := by
  classical
  -- `toEuclideanLin` turns matrix product into composition of operators.
  have hmul : ∀ M P : Matrix (Fin N) (Fin N) 𝕜,
      (M * P).toEuclideanLin = M.toEuclideanLin ∘ₗ P.toEuclideanLin := by
    intro M P; ext v
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec]
  -- `Bop = toEuclideanLin B` is a positive invertible operator (7.61).
  obtain ⟨hBsym, hBq⟩ := (posDef_iff_toEuclideanLin B).mp hB
  obtain ⟨hBoppos, hBopinj⟩ := (positive_invertible_iff hBsym).mpr hBq
  -- positive square root `Rop` with `Rop ∘ Rop = Bop`.
  obtain ⟨Rop, hRoppos, hRopRop⟩ := LADR.Section_7C.exists_positive_sqrt hBoppos
  have hRopinj : Function.Injective Rop := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hBopinj
    rw [map_zero, ← hRopRop, LinearMap.comp_apply, hv, map_zero]
  -- matrix `A` of `Rop`; its columns are linearly independent.
  set A := Matrix.toEuclideanLin.symm Rop with hAdef
  have hARop : A.toEuclideanLin = Rop := LinearEquiv.apply_symm_apply _ _
  have hAcol : ∀ i, (WithLp.toLp 2 (A.col i) : EuclideanSpace 𝕜 (Fin N))
      = Rop (EuclideanSpace.single i 1) := by
    intro i
    rw [← hARop, Matrix.toLpLin_apply]
    ext k
    simp [EuclideanSpace.single, Matrix.mulVec_single, Matrix.col_apply]
  have hA : LinearIndependent 𝕜 A.col := by
    have hbasis : LinearIndependent 𝕜
        (fun i : Fin N => (EuclideanSpace.single i 1 : EuclideanSpace 𝕜 (Fin N))) := by
      have h := (EuclideanSpace.basisFun (Fin N) 𝕜).orthonormal.linearIndependent
      have he : (fun i : Fin N => (EuclideanSpace.single i 1 : EuclideanSpace 𝕜 (Fin N)))
          = ⇑(EuclideanSpace.basisFun (Fin N) 𝕜) := by
        ext i : 1
        simp [EuclideanSpace.basisFun_apply]
      rw [he]; exact h
    have hmap := hbasis.map' (Rop : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
      (LinearMap.ker_eq_bot.mpr hRopinj)
    have heq : (fun i => (WithLp.toLp 2 (A.col i) : EuclideanSpace 𝕜 (Fin N)))
        = ⇑Rop ∘ fun i => (EuclideanSpace.single i 1 : EuclideanSpace 𝕜 (Fin N)) := funext hAcol
    rw [← heq] at hmap
    -- descend from the `EuclideanSpace` lift back to the plain columns
    exact hmap.map' (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).injective)
  -- QR factorization of `A` and the Cholesky identity.
  obtain ⟨Q, R, hQ, hRt, hRd, hAQR⟩ := QR_factorization A hA
  refine ⟨R, hRt, hRd, ?_⟩
  have hAA : Aᴴ * A = B := by
    apply Matrix.toEuclideanLin.injective
    rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hARop,
      (LADR.Section_7C.isPositive_iff_symmetric_nonneg Rop).mp hRoppos |>.1.adjoint_eq, hRopRop]
  have hQuni : Qᴴ * Q = 1 := ((mem_unitaryGroup_iff_conjTranspose Q).mp hQ).1
  rw [← hAA, hAQR, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q R,
    hQuni, Matrix.one_mul]

/-- 7.63 Cholesky factorization (uniqueness). Following Axler: if {lit}`B = Aᴴ A` with
{lit}`A` invertible (here {lit}`A = R₁`) and {lit}`B = Sᴴ S` with {lit}`S = R₂` upper
triangular with positive diagonal, then {lit}`S` is invertible because {lit}`B` is
(Exercise 3D.11), {lit}`A S⁻¹` is unitary because
{lit}`(A S⁻¹)ᴴ (A S⁻¹) = (Sᴴ)⁻¹ B S⁻¹ = I`, and {lit}`A = (A S⁻¹) S` is a QR factorization of
{lit}`A`; uniqueness of the QR factorization (7.58) gives {lit}`S = R₁`. -/
@[avoiding Matrix.blockTriangular_inv_of_blockTriangular, Matrix.det_of_isUpperTriangular]
theorem cholesky_unique {N : ℕ} (B R₁ R₂ : Matrix (Fin N) (Fin N) 𝕜) (hB : B.PosDef)
    (hR₁t : R₁.BlockTriangular id)
    (hR₁d : ∀ i, 0 < R₁ i i) (hB₁ : B = R₁ᴴ * R₁)
    (hR₂t : R₂.BlockTriangular id)
    (hR₂d : ∀ i, 0 < R₂ i i) (hB₂ : B = R₂ᴴ * R₂) :
    R₁ = R₂ := by
  -- `B` is invertible (7.61), hence so is any `R` with `B = Rᴴ R` (Exercise 3D.11)
  have hRinj : ∀ R : Matrix (Fin N) (Fin N) 𝕜, B = Rᴴ * R → Function.Injective R.mulVec :=
    fun R hR x y hxy => hB.mulVec_injective (by rw [hR, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hxy])
  have hR₁ind : LinearIndependent 𝕜 R₁.col := Matrix.linearIndependent_col_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp (hRinj R₁ hB₁))
  have hR₂u : IsUnit R₂.det := (Matrix.isUnit_iff_isUnit_det R₂).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (hRinj R₂ hB₂))
  -- `U = R₁ R₂⁻¹` is unitary and `R₁ = U R₂`
  set U := R₁ * R₂⁻¹ with hUdef
  have hUR : U * R₂ = R₁ := by
    rw [hUdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₂u, Matrix.mul_one]
  have hUU : Uᴴ * U = 1 := by
    calc Uᴴ * U = (R₂⁻¹)ᴴ * (R₁ᴴ * R₁) * R₂⁻¹ := by
          rw [hUdef, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (R₂ * R₂⁻¹)ᴴ * (R₂ * R₂⁻¹) := by
          rw [← hB₁, hB₂, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hR₂u, Matrix.conjTranspose_one, Matrix.one_mul]
  have hU : U ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
    ((tfae_mem_unitaryGroup U).out 1 4).mp ((orthonormal_columns_iff U).mpr hUU)
  -- `R₁ = I R₁ = U R₂` are two QR factorizations of `R₁`
  exact (QR_unique R₁ 1 R₁ U R₂ hR₁ind (one_mem _) hR₁t hR₁d (Matrix.one_mul R₁).symm
    hU hR₂t hR₂d hUR.symm).2

/-- 7.63 Cholesky factorization, existence and uniqueness in one statement: a positive
definite {lit}`B` has a *unique* upper-triangular {lit}`R` with positive real diagonal and
{lit}`B = Rᴴ R`. This is {name}`cholesky_factorization` and {name}`cholesky_unique`
packaged as an {lit}`∃!`, the analogue of {name}`QR_factorization_existsUnique`. -/
theorem cholesky_factorization_existsUnique {N : ℕ} (B : Matrix (Fin N) (Fin N) 𝕜)
    (hB : B.PosDef) :
    ∃! R : Matrix (Fin N) (Fin N) 𝕜,
      R.BlockTriangular id ∧ (∀ i, 0 < R i i) ∧ B = Rᴴ * R := by
  obtain ⟨R, hRt, hRd, hBR⟩ := cholesky_factorization B hB
  refine ⟨R, ⟨hRt, hRd, hBR⟩, ?_⟩
  rintro R' ⟨hR't, hR'd, hBR'⟩
  exact cholesky_unique B R' R hB hR't hR'd hBR' hRt hRd hBR

/-! # Exercises 7D -/

/-- 7D.1 Suppose {lit}`dim V ≥ 2`. Then {lit}`S` is an isometry iff it maps every
orthonormal list of length two to an orthonormal list. -/
theorem exercise_7D_1 (hV : 2 ≤ finrank 𝕜 V) (S : V →ₗ[𝕜] W) :
    Isometry S ↔ ∀ e : Fin 2 → V, Orthonormal 𝕜 e → Orthonormal 𝕜 (fun i => S (e i)) := by
  -- we already proved Isometry ↔ S e is orthonormal set
  -- which is equivalent to the each pair being orthnormal, since the condition
  -- acts on 1 or 2 vectors only (1 for ‖.‖ = 1 and 2 for ⟪ei, ej⟫ = 0)
  constructor
  · -- an isometry preserves inner products (7.49 (a) ⟹ (c)), hence orthonormality
    intro h e he
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    rw [(isometry_iff_inner S).mp h, he]
  · intro h
    let b := stdOrthonormalBasis 𝕜 V
    -- for `i ≠ j`, the pair `bᵢ, bⱼ` is orthonormal, hence so is `S bᵢ, S bⱼ`
    have hpair : ∀ i j, i ≠ j → Orthonormal 𝕜 (fun k => S (b (![i, j] k))) := by
      intro i j hij
      refine h _ (b.orthonormal.comp ![i, j] fun k l hkl => ?_)
      fin_cases k <;> fin_cases l <;> simp_all [eq_comm]
    -- by 7.49 (d) ⟹ (a) it suffices that `S b₁, …, S bₙ` is orthonormal
    refine (isometry_iff_orthonormal_image b S).mpr ⟨fun i => ?_, fun i j hij => ?_⟩
    · -- `‖S bᵢ‖ = 1`: pair `bᵢ` with some other `bⱼ`, which exists since `dim V ≥ 2`
      obtain ⟨j, hj⟩ : ∃ j : Fin (finrank 𝕜 V), i ≠ j := by
        by_contra! hall
        have : (⟨0, by omega⟩ : Fin (finrank 𝕜 V)) = ⟨1, by omega⟩ :=
          (hall _).symm.trans (hall _)
        simp [Fin.ext_iff] at this
      simpa using (hpair i j hj).1 0
    · -- `⟨S bᵢ, S bⱼ⟩ = 0` for `i ≠ j`
      simpa using (hpair i j hij).2 (show (0 : Fin 2) ≠ 1 by decide)

/-- 7D.2 A nonzero {lit}`T` is a scalar multiple of an isometry iff {lit}`T`
preserves orthogonality. -/
theorem exercise_7D_2 (T : V →ₗ[𝕜] W) (hT : T ≠ 0) :
    (∃ (c : 𝕜) (S : V →ₗ[𝕜] W), Isometry S ∧ T = c • S) ↔
      ∀ u v, ⟪u, v⟫_𝕜 = 0 → ⟪T u, T v⟫_𝕜 = 0 := by
  -- => ⟪T u, T v⟫ = ⟪c • S u, c • S v⟫ = |c|^2 ⟪S u, S v⟫ = |c|^2 ⟪u, v⟫
  -- so orthogonality is preserved
  -- <= take an orthonormal basis ⟪ei, ej⟫
  --    by perservation ⟪T ei, T ej⟫ = 0 for i ≠ j.
  --    ⟪ei + ej, ei - ej⟫ = 0,
  --    so ⟪T (ei + ej), T (ei - ej)⟫ = 0, so ‖T ei‖^2 = ‖T ej‖^2
  --    call that quantity c^2, c ≠ 0, since T ≠ 0, and define S := (1 / c) • T
  --    which will be an isometry, since it has S e being orthogonal set
  constructor
  · rintro ⟨c, S, hS, rfl⟩ u v huv
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      (isometry_iff_inner S).mp hS, huv, mul_zero, mul_zero]
  · intro h
    let b := stdOrthonormalBasis 𝕜 V
    have hb := b.orthonormal
    -- by perservation ⟪T ei, T ej⟫ = 0 for i ≠ j
    have horth : ∀ i j, i ≠ j → ⟪T (b i), T (b j)⟫_𝕜 = 0 := fun i j hij =>
      h _ _ (hb.2 hij)
    -- ⟪ei + ej, ei - ej⟫ = 0, so ⟪T (ei + ej), T (ei - ej)⟫ = 0, so ‖T ei‖^2 = ‖T ej‖^2
    have hnorm : ∀ i j, ‖T (b i)‖ = ‖T (b j)‖ := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · rfl
      have h0 : ⟪b i + b j, b i - b j⟫_𝕜 = 0 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, hb.2 hij, hb.2 hij.symm,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hb.1 i, hb.1 j]
        ring
      have h1 := h _ _ h0
      rw [map_add, map_sub, inner_add_left, inner_sub_right, inner_sub_right, horth i j hij,
        horth j i hij.symm, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        sub_zero, zero_sub, ← sub_eq_add_neg, sub_eq_zero] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h1)
    -- call that quantity c (we take the norm, `c = ‖T ei‖`); c ≠ 0, since T ≠ 0
    obtain ⟨i₀, hi₀⟩ : ∃ i, T (b i) ≠ 0 := by
      by_contra! hall
      exact hT (b.toBasis.ext fun i => by simpa using hall i)
    set c := ‖T (b i₀)‖ with hc
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mpr hi₀
    -- define S := (1 / c) • T
    refine ⟨(c : 𝕜), (c : 𝕜)⁻¹ • T, ?_, ?_⟩
    · -- which will be an isometry, since it has S e being orthogonal set (7.49)
      refine (isometry_iff_orthonormal_image b _).mpr ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only
        rw [LinearMap.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg
          (norm_nonneg _), hnorm i i₀, ← hc, inv_mul_cancel₀ hc0]
      · dsimp only
        rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
          horth i j hij, mul_zero, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hc0), one_smul]

/-- 7D.3(a) The product of two unitary operators is unitary. -/
theorem exercise_7D_3a {S T : V →ₗ[𝕜] V} (hS : S ∈ unitary (V →ₗ[𝕜] V))
    (hT : T ∈ unitary (V →ₗ[𝕜] V)) : S ∘ₗ T ∈ unitary (V →ₗ[𝕜] V) := by
  -- use the S*S = I characterization
  -- (ST)*ST = T*S*ST = T* I T = T*T = I
  rw [mem_unitary_iff_isometry, isometry_iff_adjoint_comp] at hS hT ⊢
  rw [LinearMap.adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc T S S∗, hS]
  exact hT

/-- 7D.3(b) The inverse of a unitary operator is unitary.

The book says {lit}`S⁻¹`; we say {lit}`S*`. These name the same operator: a unitary
{lit}`S` is invertible with {lit}`S⁻¹ = S*`, since {lit}`S* S = S S* = I`
({name}`mem_unitary_inverse`, which is 7.53(c)). Stating the exercise for
{lit}`S*` avoids wrapping it in a {lit}`V ≃ₗ[𝕜] V` or {name}`Ring.inverse` just to
name the inverse, and loses nothing: {lit}`S*` *is* the inverse whose unitarity the
exercise asks about. -/
theorem exercise_7D_3b {S : V →ₗ[𝕜] V} (hS : S ∈ unitary (V →ₗ[𝕜] V)) :
    S∗ ∈ unitary (V →ₗ[𝕜] V) := by
  -- using the S* S = I characterization
  -- (S**) S* = S S* = I
  rw [mem_unitary_iff_isometry, isometry_iff_adjoint_comp, LinearMap.adjoint_adjoint]
  exact (mem_unitary_inverse hS).2

/-- 7D.4 Over {lit}`ℂ`, for self-adjoint {lit}`A, B`, the operator {lit}`A + iB` is
unitary iff {lit}`AB = BA` and {lit}`A² + B² = I`. -/
theorem exercise_7D_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E}
    (hA : LinearMap.IsSymmetric A) (hB : LinearMap.IsSymmetric B) :
    A + Complex.I • B ∈ unitary (E →ₗ[ℂ] E) ↔
      (A ∘ₗ B = B ∘ₗ A ∧ A ∘ₗ A + B ∘ₗ B = 1) := by
  -- again using S*S = I characterization for unitarity
  -- (A + iB)* = A - iB
  -- (A + iB)* (A + iB) = (A - iB)(A + iB) = A² + B² + i(AB - BA)
  -- and (A + iB)(A + iB)* = A² + B² - i(AB - BA); both equal I
  -- iff AB - BA = 0 and A² + B² = I, i.e., AB = BA and A² + B² = I
  rw [mem_unitary_iff_adjoint]
  -- (A + iB)* = A - iB
  have hadj : (A + Complex.I • B)∗ = A - Complex.I • B := by
    rw [LADR.Section_7A.adjoint_add, LADR.Section_7A.adjoint_smul, hA.adjoint_eq,
      hB.adjoint_eq, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [hadj]
  simp only [← Module.End.mul_eq_comp]
  -- (A - iB)(A + iB) = A² + B² + i(AB - BA), and dually (A + iB)(A - iB) = A² + B² - i(AB - BA)
  have hP : (A - Complex.I • B) * (A + Complex.I • B) =
      (A * A + B * B) + Complex.I • (A * B - B * A) := by
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp
  have hQ : (A + Complex.I • B) * (A - Complex.I • B) =
      (A * A + B * B) - Complex.I • (A * B - B * A) := by
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp
  rw [hP, hQ]
  constructor
  · rintro ⟨h1, h2⟩
    -- subtracting the two equations: 2i(AB - BA) = 0
    have hY : A * B - B * A = 0 := by
      have h3 : (2 * Complex.I) • (A * B - B * A) = 0 := by
        rw [mul_smul, two_smul]
        calc _ = (A * A + B * B + Complex.I • (A * B - B * A))
              - (A * A + B * B - Complex.I • (A * B - B * A)) := by abel
          _ = 0 := by rw [h1, h2, sub_self]
      exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    refine ⟨sub_eq_zero.mp hY, ?_⟩
    rwa [hY, smul_zero, add_zero] at h1
  · rintro ⟨hAB, hX⟩
    rw [hAB, sub_self, smul_zero, add_zero, sub_zero, hX]
    exact ⟨rfl, rfl⟩

/-- 7D.5 The following are equivalent: (a) {lit}`S` is a self-adjoint unitary;
(b) {lit}`S = 2P − I` for an orthogonal projection {lit}`P`; (c) {lit}`S = 1` on
some {lit}`U` and {lit}`S = −1` on {lit}`U⟂`. -/
theorem exercise_7D_5 (S : V →ₗ[𝕜] V) :
    [LinearMap.IsSymmetric S ∧ S ∈ unitary (V →ₗ[𝕜] V),
      ∃ U : Submodule 𝕜 V, S = 2 • (U.starProjection : V →ₗ[𝕜] V) - 1,
      ∃ U : Submodule 𝕜 V, (∀ u ∈ U, S u = u) ∧ ∀ w ∈ Uᗮ, S w = -w].TFAE := by
  -- 1 => 2 use the 7A20 characterization for Proj - P* = P and P^2 = P
  --   define P = (S + I) / 2, clearly P is self-adjoint
  --   and P^2 = 1/4 * (S^2 + 2S + I) = 1/4 * (2 I + 2 S) = 1/2 (S + I) = P
  -- 2 => 3 for u ∈ u , (2P - I)u = 2 u - u = u, and for w ∈ uᗮ, (2P - I)w = 0 - w = -w
  -- 3 => 1
  --   for self-adjoint, take v = u + w and v' = u' + w' with u, u' ∈ U and w, w' ∈ Uᗮ,
  --   then ⟪S v, v'⟫ = ⟪u - w, u' + w'⟫ = ⟪u, u'⟫ - ⟪w, w'⟫ = ⟪v, S v'⟫
  --   for unitary, take v = u + w, with u ∈ U and w ∈ Uᗮ
  --    then ∥S v∥² = ∥u - w∥² = ∥u∥² + ∥w∥² = ∥v∥²
  tfae_have 1 → 2 := by
    rintro ⟨hsym, hunit⟩
    -- S* = S and S*S = I give S² = I
    have hSS : S ∘ₗ S = 1 := by
      have h := ((mem_unitary_iff_adjoint S).mp hunit).1
      rwa [hsym.adjoint_eq] at h
    -- define P = (S + I) / 2, clearly P is self-adjoint
    set P : V →ₗ[𝕜] V := (2 : 𝕜)⁻¹ • (S + 1) with hPdef
    have hPsym : P.IsSymmetric := by
      intro x y
      simp only [hPdef, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hsym x y,
        map_inv₀, map_ofNat]
    -- P^2 = 1/4 * (S^2 + 2S + I) = 1/4 * (2 I + 2 S) = 1/2 (S + I) = P
    have hPP : P ∘ₗ P = P := by
      rw [← Module.End.mul_eq_comp] at hSS ⊢
      simp only [hPdef, smul_mul_smul_comm, add_mul, mul_add, hSS, mul_one, one_mul]
      match_scalars <;> norm_num
    obtain ⟨U, hU⟩ := ((LADR.Section_7A.exercise_7A_20 P hPP).out 1 3).mp hPsym
    refine ⟨U, ?_⟩
    rw [hU, hPdef, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
    norm_num
  -- for u ∈ U, (2P - I)u = 2 u - u = u, and for w ∈ Uᗮ, (2P - I)w = 0 - w = -w
  tfae_have 2 → 3 := by
    rintro ⟨U, rfl⟩
    refine ⟨U, fun u hu => ?_, fun w hw => ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        ContinuousLinearMap.coe_coe, (LADR.Section_6C.starProjection_eq_self_iff U u).mpr hu]
      rw [two_nsmul, add_sub_cancel_right]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        ContinuousLinearMap.coe_coe, LADR.Section_6C.starProjection_eq_zero_of_mem_orthogonal hw,
        smul_zero, zero_sub]
  tfae_have 3 → 1 := by
    rintro ⟨U, hU, hW⟩
    -- every v is u + w with u ∈ U and w ∈ Uᗮ, and then S v = u - w
    have hdec : ∀ v : V, ∃ u ∈ U, ∃ w ∈ Uᗮ, v = u + w ∧ S v = u - w := by
      intro v
      have hw := LADR.Section_6C.sub_starProjection_mem_orthogonal U v
      refine ⟨_, U.starProjection_apply_mem v, _, hw, (add_sub_cancel _ _).symm, ?_⟩
      conv_lhs => rw [← add_sub_cancel (U.starProjection v) v]
      rw [map_add, hU _ (U.starProjection_apply_mem v), hW _ hw]
      abel
    refine ⟨fun v v' => ?_, (mem_unitary_iff_isometry S).mpr ((isometry_iff_norm S).mpr
      fun v => ?_)⟩
    · -- ⟪S v, v'⟫ = ⟪u - w, u' + w'⟫ = ⟪u, u'⟫ - ⟪w, w'⟫ = ⟪v, S v'⟫
      obtain ⟨u, hu, w, hw, rfl, hSv⟩ := hdec v
      obtain ⟨u', hu', w', hw', rfl, hSv'⟩ := hdec v'
      rw [hSv, hSv', inner_sub_left, inner_add_right, inner_add_right, inner_add_left,
        inner_sub_right, inner_sub_right, Submodule.inner_right_of_mem_orthogonal hu hw',
        Submodule.inner_left_of_mem_orthogonal hu' hw]
      ring
    · -- ∥S v∥² = ∥u - w∥² = ∥u∥² + ∥w∥² = ∥v∥²
      obtain ⟨u, hu, w, hw, rfl, hSv⟩ := hdec v
      rw [hSv, norm_sub_eq_norm_add (Submodule.inner_left_of_mem_orthogonal hu hw)]
  tfae_finish

/-- 7D.6 Two normal operators on {lit}`𝔽³` with eigenvalues {lit}`2, 5, 7` are
unitarily equivalent. -/
theorem exercise_7D_6
    (T₁ T₂ : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3))
    (hN1 : IsStarNormal T₁) (hN2 : IsStarNormal T₂)
    (he1 : ∀ μ : 𝕜, HasEigenvalue T₁ μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 7)
    (he2 : ∀ μ : 𝕜, HasEigenvalue T₂ μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 7) :
    ∃ S : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3),
      S ∈ unitary (EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3)) ∧
        T₁ = S∗ ∘ₗ T₂ ∘ₗ S := by
  -- name the corresponding eigenvectors for T₁ - v₁ for eigenvalue 2, v₂ for 5 and ∨3 for 7
  -- we know eigenvectors are linearly independent
  -- since T₁ is normal, they are also orthogonal. Finally, normalize v₁,v₂,v₃ to have them be
  -- an othrogonal basis for V (since dimension matches too)
  -- do the same process to obtain an eigenbasis for T₂ - w₁,w₂,w₃.
  -- Finally define, Svᵢ = wᵢ, since S takes orthonormal basis to orthronomal, it is unitary.
  -- Since S∗S = I, S∗wᵢ = vᵢ, thus T₁v₁ = 2v₁ and S∗T₂S v₁ = 2∨₁ too
  -- analogously for rest of vᵢ, and since it is a basis the opeartor equality is proved
  let lam : Fin 3 → 𝕜 := ![2, 5, 7]
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [lam] at hij
  -- the eigenbasis construction, done once for both operators
  have key : ∀ T : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3), IsStarNormal T →
      (∀ μ : 𝕜, HasEigenvalue T μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 7) →
      ∃ b : OrthonormalBasis (Fin 3) 𝕜 (EuclideanSpace 𝕜 (Fin 3)), ∀ i, T (b i) = lam i • b i := by
    intro T hN he
    -- name the corresponding eigenvectors v₁, v₂, v₃ for 2, 5, 7
    have hev : ∀ i, HasEigenvalue T (lam i) := fun i => (he _).mpr (by fin_cases i <;> simp [lam])
    choose v hv using fun i => (hev i).exists_hasEigenvector
    -- normalize them
    let e : Fin 3 → EuclideanSpace 𝕜 (Fin 3) := fun i => (‖v i‖ : 𝕜)⁻¹ • v i
    have hTe : ∀ i, T (e i) = lam i • e i := fun i => by
      rw [map_smul, (hv i).apply_eq_smul, smul_comm]
    -- since T is normal, they are orthogonal (7.22)
    have he_on : Orthonormal 𝕜 e := by
      refine ⟨fun i => ?_, fun i j hij => LADR.Section_7A.orthogonal_eigenvectors hN
        (hlam.ne hij) (hTe i) (hTe j)⟩
      exact norm_smul_inv_norm (𝕜 := 𝕜) (hv i).2
    -- an orthonormal list of length 3 = dim 𝔽³ is an orthonormal basis (6.28)
    obtain ⟨b, hb⟩ := LADR.Section_6B.orthonormalBasis_of_length e he_on (by simp)
    exact ⟨b, fun i => by rw [hb, hTe]⟩
  obtain ⟨b₁, hb₁⟩ := key T₁ hN1 he1
  obtain ⟨b₂, hb₂⟩ := key T₂ hN2 he2
  -- define S vᵢ = wᵢ
  let S := b₁.toBasis.constr 𝕜 (fun i => b₂ i)
  have hS : ∀ i, S (b₁ i) = b₂ i := fun i => by
    simp [S]
  -- S takes an orthonormal basis to an orthonormal list, so it is unitary
  have hSu : S ∈ unitary (EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3)) := by
    rw [mem_unitary_iff_orthonormal_image b₁]
    simpa only [hS] using b₂.orthonormal
  refine ⟨S, hSu, b₁.toBasis.ext fun i => ?_⟩
  -- S∗ S = I gives S∗ wᵢ = vᵢ, so S∗ T₂ S vᵢ = λᵢ vᵢ = T₁ vᵢ
  have hSS : S∗ (b₂ i) = b₁ i := by
    rw [← hS, ← LinearMap.comp_apply, (mem_unitary_inverse hSu).1, Module.End.one_apply]
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, hS, hb₁, hb₂, map_smul, hSS]

/-- 7D.7 -/
-- use diag(2,2,5,7) and diag(2,5,5,7)
-- clearly self-adjoint as diag and eigenvalues match spec
-- to prove no unitary S with T₁ = S*T₂S exists
-- prove a lemma that for any T and unitary S
-- E(T, λ) ≅ E(S∗TS, λ) (direct iso constructed through S and S* as inverse)
-- then simply observe dim E(T₁,2) =2 and dim E(T₂,2) = 1
noncomputable def exercise_7D_7_T₁ :
    EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  Matrix.toEuclideanLin (Matrix.diagonal ![2, 2, 5, 7])

/-- The second witness operator for 7D.7. -/
noncomputable def exercise_7D_7_T₂ :
    EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  Matrix.toEuclideanLin (Matrix.diagonal ![2, 5, 5, 7])

/-- A diagonal operator acts coordinatewise. -/
theorem exercise_7D_7_diag_apply (d : Fin 4 → 𝕜) (v : EuclideanSpace 𝕜 (Fin 4)) (i : Fin 4) :
    Matrix.toEuclideanLin (Matrix.diagonal d) v i = d i * v i := by
  simp [Matrix.mulVec_diagonal]

/-- A diagonal operator with real (self-conjugate) entries is self-adjoint. -/
theorem exercise_7D_7_diag_isSymmetric (d : Fin 4 → 𝕜) (hd : ∀ i, conj (d i) = d i) :
    (Matrix.toEuclideanLin (Matrix.diagonal d)).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, exercise_7D_7_diag_apply, RCLike.inner_apply, map_mul, hd]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The eigenvalues of a diagonal operator are its diagonal entries. -/
theorem exercise_7D_7_diag_hasEigenvalue (d : Fin 4 → 𝕜) (μ : 𝕜) :
    HasEigenvalue (Matrix.toEuclideanLin (Matrix.diagonal d)) μ ↔ ∃ i, d i = μ := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hall
      exact hv.2 (by ext i; simp [hall i])
    have := congrArg (· i) hv.apply_eq_smul
    simp only [exercise_7D_7_diag_apply, PiLp.smul_apply, smul_eq_mul] at this
    exact ⟨i, mul_right_cancel₀ hi this⟩
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single i 1)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
    ext j
    rw [exercise_7D_7_diag_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

theorem exercise_7D_7_isSymmetric_T₁ :
    LinearMap.IsSymmetric (exercise_7D_7_T₁ (𝕜 := 𝕜)) :=
  exercise_7D_7_diag_isSymmetric _ fun i => by fin_cases i <;> simp [map_ofNat]

theorem exercise_7D_7_isSymmetric_T₂ :
    LinearMap.IsSymmetric (exercise_7D_7_T₂ (𝕜 := 𝕜)) :=
  exercise_7D_7_diag_isSymmetric _ fun i => by fin_cases i <;> simp [map_ofNat]

theorem exercise_7D_7_eigenvalues_T₁ (μ : 𝕜) :
    HasEigenvalue exercise_7D_7_T₁ μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 7 := by
  rw [exercise_7D_7_T₁, exercise_7D_7_diag_hasEigenvalue]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem exercise_7D_7_eigenvalues_T₂ (μ : 𝕜) :
    HasEigenvalue exercise_7D_7_T₂ μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 7 := by
  rw [exercise_7D_7_T₂, exercise_7D_7_diag_hasEigenvalue]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]

/-- The lemma of the sketch: for unitary {lit}`S`, {lit}`v ↦ S v` is an isomorphism
{lit}`E(S*TS, λ) ≅ E(T, λ)`, so the two eigenspaces have the same dimension. We realize it
as {lit}`E(S*TS, λ) = S*(E(T, λ))` with {lit}`S*` invertible. -/
theorem exercise_7D_7_finrank_eigenspace_conj {S T : V →ₗ[𝕜] V}
    (hS : S ∈ unitary (V →ₗ[𝕜] V)) (μ : 𝕜) :
    finrank 𝕜 (Module.End.eigenspace (S∗ ∘ₗ T ∘ₗ S) μ) =
      finrank 𝕜 (Module.End.eigenspace T μ) := by
  obtain ⟨h1, h2⟩ := mem_unitary_inverse hS
  -- S* is invertible with inverse S
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofLinearMap S∗ S h1 h2
  have hmap : (Module.End.eigenspace T μ).map (e : V →ₗ[𝕜] V) =
      Module.End.eigenspace (S∗ ∘ₗ T ∘ₗ S) μ := by
    ext v
    rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    have hSv : ∀ w, S (S∗ w) = w := fun w => LinearMap.congr_fun h2 w
    have hSv' : ∀ w, S∗ (S w) = w := fun w => LinearMap.congr_fun h1 w
    change T (S v) = μ • S v ↔ S∗ (T (S v)) = μ • v
    constructor
    · -- apply S*: S*TSv = μ S*Sv = μ v
      intro h; rw [h, map_smul, hSv']
    · -- apply S: TSv = S S*TSv = μ Sv
      intro h; rw [← hSv (T (S v)), h, map_smul]
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- 7D.7 -/
theorem exercise_7D_7 :
    ¬ ∃ S : EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4),
      S ∈ unitary (EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4)) ∧
        exercise_7D_7_T₁ = S∗ ∘ₗ exercise_7D_7_T₂ ∘ₗ S := by
  rintro ⟨S, hS, hT⟩
  let e : Fin 4 → EuclideanSpace 𝕜 (Fin 4) := fun i => EuclideanSpace.single i 1
  -- dim E(T₁, 2) ≥ 2: it contains the orthonormal pair e₀, e₁
  have h1 : 2 ≤ finrank 𝕜 (Module.End.eigenspace (exercise_7D_7_T₁ (𝕜 := 𝕜)) 2) := by
    have hon : Orthonormal 𝕜 (e ∘ ![0, 1]) := by
      have hfun : e ∘ ![0, 1] = EuclideanSpace.basisFun (Fin 4) 𝕜 ∘ ![0, 1] := by
        funext k; simp [e]
      rw [hfun]
      refine (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.comp ![0, 1] ?_
      intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all
    have hli := LADR.Section_6B.orthonormal_linearIndependent hon
    have hle : Submodule.span 𝕜 (Set.range (e ∘ ![0, 1])) ≤
        Module.End.eigenspace exercise_7D_7_T₁ 2 := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      ext j
      rw [exercise_7D_7_T₁, exercise_7D_7_diag_apply]
      fin_cases k <;> fin_cases j <;> simp [e]
    have := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  -- dim E(T₂, 2) ≤ 1: it lies in span(e₀)
  have h2 : finrank 𝕜 (Module.End.eigenspace (exercise_7D_7_T₂ (𝕜 := 𝕜)) 2) ≤ 1 := by
    have hle : Module.End.eigenspace (exercise_7D_7_T₂ (𝕜 := 𝕜)) 2 ≤ 𝕜 ∙ e 0 := by
      intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hc : ∀ j, (![2, 5, 5, 7] : Fin 4 → 𝕜) j * v j = 2 * v j := fun j => by
        have := congrArg (· j) hv
        simpa only [exercise_7D_7_T₂, exercise_7D_7_diag_apply, PiLp.smul_apply,
          smul_eq_mul] using this
      refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
      ext j
      fin_cases j
      · simp [e]
      · have := hc 1; norm_num at this; simp [e, this]
      · have := hc 2; norm_num at this; simp [e, this]
      · have := hc 3; norm_num at this; simp [e, this]
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton (by simp [e])] at this
  -- but the iso lemma makes the two dimensions equal
  have := exercise_7D_7_finrank_eigenspace_conj (T := exercise_7D_7_T₂) hS 2
  rw [← hT] at this
  omega

universe u in
/-- 7D.8 *Prove or counterexample.* If {lit}`S ∈ ℒ(V)` and there is an orthonormal
basis {lit}`e₁, …, eₙ` of {lit}`V` with {lit}`‖S eₖ‖ = 1` for each {lit}`eₖ`, is
{lit}`S` unitary? The space is quantified inside the proposition, since a
counterexample is allowed to choose it; it shares the universe of {lit}`𝕜` so that a
counterexample in {lit}`𝔽²` can instantiate it. -/
def exercise_7D_8 {𝕜 : Type u} [RCLike 𝕜] :
    Decidable (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [FiniteDimensional 𝕜 E] (S : E →ₗ[𝕜] E) (n : ℕ) (e : OrthonormalBasis (Fin n) 𝕜 E),
      (∀ k, ‖S (e k)‖ = 1) → S ∈ unitary (E →ₗ[𝕜] E)) := by
  -- first line should be `apply isTrue` or `apply isFalse`
  apply isFalse
  -- only normal is not enough, we want Se1 orthogonal to Se2, so pick something that has
  -- then non-orthogonal, e.g. (1/√2 1; 1/√2 0) with standard basis for F^2
  -- so ‖Se₁‖ = ‖Se₂‖ = 1, but ⟪Se₁, Se₂⟫ = 1/√2 ≠ 0, thus not unitary
  intro h
  let c : 𝕜 := ((Real.sqrt 2)⁻¹ : ℝ)
  let S := Matrix.toEuclideanLin !![c, 1; c, 0]
  let b := EuclideanSpace.basisFun (Fin 2) 𝕜
  have hS0 : S (b 0) = !₂[c, c] := by ext i; fin_cases i <;> simp [S, b]
  have hS1 : S (b 1) = !₂[1, 0] := by ext i; fin_cases i <;> simp [S, b]
  have hc : ‖c‖ ^ 2 = 2⁻¹ := by
    simp only [c, RCLike.norm_ofReal, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
  -- ‖Se₁‖ = ‖Se₂‖ = 1
  have hnorm : ∀ k, ‖S (b k)‖ = 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq]
    · rw [hS0]; simp [Fin.sum_univ_two, hc]; norm_num
    · rw [hS1]; simp [Fin.sum_univ_two]
  have hu := h (EuclideanSpace 𝕜 (Fin 2)) S 2 b hnorm
  -- unitary would make Se₁, Se₂ orthonormal (7.53), but ⟪Se₁, Se₂⟫ = 1/√2 ≠ 0
  have h0 := ((mem_unitary_iff_orthonormal_image b S).mp hu).2 (show (0 : Fin 2) ≠ 1 by decide)
  simp only [hS0, hS1, PiLp.inner_apply, Fin.sum_univ_two] at h0
  simp [c] at h0

/-- 7D.9 Over {lit}`ℂ`, if every eigenvalue of {lit}`T` has absolute value 1 and
{lit}`‖T v‖ ≤ ‖v‖` for all {lit}`v`, then {lit}`T` is unitary. -/
theorem exercise_7D_9 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (h1 : ∀ μ : ℂ, HasEigenvalue T μ → ‖μ‖ = 1) (h2 : ∀ v, ‖T v‖ ≤ ‖v‖) :
    T ∈ unitary (E →ₗ[ℂ] E) := by
  -- take an orthonormal basis s.t. T is upper triangular matrix A in it.
  -- by eigenvalue hypothesis ‖Aii‖ = 1, but now ‖T ei‖ ≤ ‖ei‖ = 1
  -- 1 ≥ ‖Tej‖² = ∑_i ‖Aij‖² = 1 + ∑ (off-diagonal terms)^2
  -- thus A is diagonal matrix, with diag entries of norm 1.
  -- which means ⟪Ai, Aj⟫ = 1 if i = j else 0, thus columns orthonormal and T is unitary
  -- (this is similar to 6b.ex17 but can't be used directly)
  obtain ⟨n, e, he, hA⟩ := LADR.Section_6B.exists_orthonormal_upperTriangular_complex T
  set A := LADR.Section_3C.matrixOf he he T with hAdef
  -- the diagonal entries are eigenvalues (5.41), so ‖Aₖₖ‖ = 1
  have hdiag : ∀ k, ‖A k k‖ = 1 := fun k =>
    h1 _ ((LADR.Section_5C.isEigenvalue_iff_diag he T hA _).mpr ⟨k, rfl⟩)
  -- column `k`: `‖T eₖ‖² = ∑ⱼ |Aⱼₖ|² ≤ ‖eₖ‖² = 1`
  have hcol : ∀ k, ∑ j, ‖A j k‖ ^ 2 ≤ 1 := by
    intro k
    have hk := h2 (e k)
    rw [LADR.Section_3C.matrixOf_spec he he T k, e.orthonormal.1 k] at hk
    rw [← LADR.Section_6B.norm_sq_sum_orthonormal e.orthonormal (fun j => A j k)]
    exact pow_le_one₀ (norm_nonneg _) hk
  -- 1 ≥ 1 + ∑ (off-diagonal terms)², so the off-diagonal entries vanish
  have hoff : ∀ j k, j ≠ k → A j k = 0 := by
    intro j k hjk
    have hk := hcol k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, one_pow] at hk
    have hsum0 : ∑ i ∈ Finset.univ.erase k, ‖A i k‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hj)
  -- thus A is diagonal: T eₖ = Aₖₖ eₖ
  have hTe : ∀ k, T (e k) = A k k • e k := by
    intro k
    rw [LADR.Section_3C.matrixOf_spec he he T k,
      Finset.sum_eq_single k (fun j _ hj => by rw [← hAdef, hoff j k hj, zero_smul])
        (by simp), ← hAdef]
  -- columns orthonormal: T e₁, …, T eₙ is orthonormal, so T is unitary (7.53)
  refine (mem_unitary_iff_orthonormal_image e T).mpr ⟨fun k => ?_, fun j k hjk => ?_⟩
  · simp only [hTe, norm_smul, hdiag, e.orthonormal.1 k, mul_one]
  · simp only [hTe, inner_smul_left, inner_smul_right, e.orthonormal.2 hjk, mul_zero]

/-- 7D.10 Over {lit}`ℂ`, for self-adjoint {lit}`T` with {lit}`‖Tv‖ ≤ ‖v‖`:
(a) {lit}`I − T²` is positive; (b) {lit}`T + i√(I − T²)` is unitary. -/
theorem exercise_7D_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : LinearMap.IsSymmetric T)
    (hnorm : ∀ v, ‖T v‖ ≤ ‖v‖) :
    (1 - T ∘ₗ T).IsPositive ∧
      T + Complex.I • LADR.Section_7C.sqrt (1 - T ∘ₗ T) ∈ unitary (E →ₗ[ℂ] E) := by
  -- a) self-adjoint (I - T²)∗ = I - T∗² = 1 - T² since T∗ = T
  --    non-negative  ⟪(1 - T²)v, v⟫ = ‖v‖² - ⟪T²v, v⟫ = ‖v‖² - ‖Tv‖² ≥ 0
  -- b) (T + i√(I − T²)* = T∗ - i√(I − T²)∗
  --    but we know T and √(I − T²) are self-adjoint (second one since I − T² is positive,
  --    and roots are also positive)
  --    so (T + i√(I − T²)* = T - i√(I − T²)
  --    (T + i√(I − T²)* (T + i√(I − T²)) = (T - i√(I − T²))(T + i√(I − T²))
  --    = T² + i(T√(I − T²) - √(I − T²)T) - (i)^2 (I - T²)
  --    (first we will show that T and √(I − T²) commute so middle term goes to 0)
  --    by earlier exercise √S is a polynomial in S
  --    so √(I - T²) = p(I - T²) = p'(T), thus it commutes with T
  --    = T² - (i)^2 (I - T²) = T² + (I - T²) = I
  have hA : (1 - T ∘ₗ T).IsPositive := by
    refine ⟨fun x y => ?_, fun v => ?_⟩
    · -- self-adjoint (I - T²)∗ = I - T∗² = 1 - T² since T∗ = T
      simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
        inner_sub_left, inner_sub_right, hT (T x) y, hT x (T y)]
    · -- non-negative ⟪(1 - T²)v, v⟫ = ‖v‖² - ⟪T²v, v⟫ = ‖v‖² - ‖Tv‖² ≥ 0
      rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply, inner_sub_left,
        hT (T v) v, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, map_sub]
      simp only [← RCLike.ofReal_pow, RCLike.ofReal_re, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm v) 2
  refine ⟨hA, ?_⟩
  set R := LADR.Section_7C.sqrt (1 - T ∘ₗ T) with hRdef
  -- T and √(I − T²) are self-adjoint
  have hTadj : T∗ = T := (LADR.Section_7A.isSelfAdjoint_iff T).mp hT
  have hRadj : R∗ = R :=
    (LADR.Section_7A.isSelfAdjoint_iff R).mp (LADR.Section_7C.sqrt_isPositive hA).isSymmetric
  have hRR : R ∘ₗ R = 1 - T ∘ₗ T := LADR.Section_7C.sqrt_comp_sqrt hA
  -- √(I - T²) = p(I - T²), so it commutes with T
  have hcomm : Commute R T := by
    have hpoly : ∀ (a b : E →ₗ[ℂ] E), Commute a b → ∀ p : Polynomial ℂ,
        Commute (Polynomial.aeval a p) b := by
      intro a b h p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact (Algebra.commute_algebraMap_left c b).mul_left (h.pow_left n)
    obtain ⟨p, hp⟩ := LADR.Section_7C.exercise_7C_17 _ hA
    rw [hRdef, hp]
    refine hpoly _ _ ?_ _
    -- I - T² commutes with T
    show (1 - T * T) * T = T * (1 - T * T)
    noncomm_ring
  -- so (T + i√(I − T²))∗ = T - i√(I − T²)
  rw [mem_unitary_iff_isometry, isometry_iff_adjoint_comp, LADR.Section_7A.adjoint_add,
    LADR.Section_7A.adjoint_smul, hTadj, hRadj, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [← Module.End.mul_eq_comp] at hRR ⊢
  -- (T - i√)(T + i√) = T² + i(T√ - √T) - i²(I - T²)
  have hexp : (T - Complex.I • R) * (T + Complex.I • R) =
      T * T + Complex.I • (T * R - R * T) + R * R := by
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp
  rw [hexp, hcomm.eq, sub_self, smul_zero, add_zero, hRR, Module.End.mul_eq_comp]
  abel

/-- 7D.11 {lit}`S` is unitary iff it maps the closed unit ball onto itself. -/
theorem exercise_7D_11 (S : V →ₗ[𝕜] V) :
    S ∈ unitary (V →ₗ[𝕜] V) ↔ (S '' {v | ‖v‖ ≤ 1}) = {v | ‖v‖ ≤ 1} := by
  -- => unitary implies ‖Sv‖ = ‖v‖, so the ball is mapped into a subset of itself.
  --    but also S is surjective, so the preimage of each point, has to be from a
  --    a point of the same norm (hence in the ball)
  -- <= assume ‖S v‖ > ‖v‖, then w = v / ‖v‖, ‖S w‖ > 1, but ‖w‖ = 1
  --    so ‖S v‖ ≤ ‖v‖
  --    then we show S is surjective
  --    for any v, we take w = v / ‖v‖, which is in the ball, hence it needs ot have
  --    a preimage. Then we multiply back to get w preimage.
  --    This also means S is injective, hence u ≠ 0 implies S u ≠ 0
  --    assume for some u ≠ 0, ‖S u‖ < ‖u‖, then take u' = u / ‖S u‖ (since we shown S u ≠ 0)
  --    then ‖S u'‖ = 1, but ‖u'‖ > 1, contradicting the assumption that the ball is mapped onto itself:
  --    S u' is in the ball, so S u' = S x for some ‖x‖ ≤ 1, and injectivity gives x = u',
  --    so ‖u'‖ ≤ 1.
  --    ‖S u‖ = ‖u‖, this unitary.
  -- scaling by a nonnegative real multiplies the norm
  have hsc : ∀ (c : ℝ) (x : V), 0 ≤ c → ‖(c : 𝕜) • x‖ = c * ‖x‖ := fun c x hc => by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
  rw [mem_unitary_iff_isometry]
  constructor
  · intro hiso
    have h := (isometry_iff_norm S).mp hiso
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; rwa [h]
    · -- S is surjective, and the preimage of w has the same norm as w
      intro hw
      obtain ⟨v, rfl⟩ := (isometry_bijective hiso).2 w
      exact ⟨v, by rwa [h] at hw, rfl⟩
  · intro hball
    have hmem : ∀ w : V, ‖w‖ ≤ 1 → ∃ u, ‖u‖ ≤ 1 ∧ S u = w := fun w hw => by
      have : w ∈ S '' {v | ‖v‖ ≤ 1} := by rw [hball]; exact hw
      exact this
    have hmap : ∀ u : V, ‖u‖ ≤ 1 → ‖S u‖ ≤ 1 := fun u hu => by
      have : S u ∈ S '' {v | ‖v‖ ≤ 1} := ⟨u, hu, rfl⟩
      rw [hball] at this
      exact this
    -- ‖S v‖ ≤ ‖v‖: w = v / ‖v‖ is in the ball, so ‖S w‖ ≤ 1
    have hle : ∀ v, ‖S v‖ ≤ ‖v‖ := by
      intro v
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 := hmap (((‖v‖⁻¹ : ℝ) : 𝕜) • v) (by
        rw [hsc _ _ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
      rw [map_smul, hsc _ _ (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one] at h1
      exact h1
    -- S is surjective: v / ‖v‖ has a preimage u, and then S (‖v‖ u) = v
    have hsurj : Function.Surjective S := by
      intro v
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, map_zero S⟩
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨u, -, hu⟩ := hmem (((‖v‖⁻¹ : ℝ) : 𝕜) • v) (by
        rw [hsc _ _ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
      refine ⟨((‖v‖ : ℝ) : 𝕜) • u, ?_⟩
      rw [map_smul, hu, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        RCLike.ofReal_one, one_smul]
    -- hence S is injective
    have hinj : Function.Injective S := LinearMap.injective_iff_surjective.mpr hsurj
    refine (isometry_iff_norm S).mpr fun u => le_antisymm (hle u) ?_
    -- if ‖S u‖ < ‖u‖, u' = u / ‖S u‖ has ‖S u'‖ = 1 but ‖u'‖ > 1;
    -- S u' has a preimage x in the ball, and injectivity forces x = u'
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have hu : u ≠ 0 := by rintro rfl; simp at hlt
    have hSu : 0 < ‖S u‖ := norm_pos_iff.mpr fun h0 => hu (hinj (h0.trans (map_zero S).symm))
    set u' := ((‖S u‖⁻¹ : ℝ) : 𝕜) • u
    obtain ⟨x, hx, hxu⟩ := hmem (S u') (by
      rw [map_smul, hsc _ _ (inv_nonneg.mpr hSu.le), inv_mul_cancel₀ hSu.ne'])
    have hx' : x = u' := hinj hxu
    rw [hx', hsc _ _ (inv_nonneg.mpr hSu.le), inv_mul_le_iff₀ hSu, mul_one] at hx
    exact absurd hlt (not_lt.mpr hx)

universe u in
/-- 7D.12 *Prove or counterexample.* If {lit}`S ∈ ℒ(V)` is invertible and
{lit}`‖S⁻¹ v‖ = ‖S v‖` for every {lit}`v`, is {lit}`S` unitary? The space shares the
universe of {lit}`𝕜` so that a counterexample in {lit}`𝔽²` can instantiate it. -/
def exercise_7D_12 {𝕜 : Type u} [RCLike 𝕜] :
    Decidable (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [FiniteDimensional 𝕜 E] (S : E ≃ₗ[𝕜] E), (∀ v, ‖S.symm v‖ = ‖S v‖) →
      (S : E →ₗ[𝕜] E) ∈ unitary (E →ₗ[𝕜] E)) := by
  -- first line should be `apply isTrue` or `apply isFalse`
  apply isFalse
  -- consider (0 2; 1/2 0), which is it is own inverse, hence satifies the condition.
  -- but not unitary as its columns are not normalized.
  intro h
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 2; 2⁻¹, 0]
  let S₀ := Matrix.toEuclideanLin A
  -- it is its own inverse
  have hinv : Function.Involutive S₀ := fun v => by
    ext i; fin_cases i <;> simp [S₀, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let S : EuclideanSpace 𝕜 (Fin 2) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    LinearEquiv.ofInvolutive S₀ hinv
  -- hence it satisfies the condition: S⁻¹ = S
  have hu := h (EuclideanSpace 𝕜 (Fin 2)) S fun v => rfl
  -- but not unitary: the first column (0, 1/2) has norm 1/2
  have hiso := isometry_norm_map ((mem_unitary_iff_isometry _).mp hu) (EuclideanSpace.single 0 1)
  have hcol : (S : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (EuclideanSpace.single 0 1) = !₂[(0 : 𝕜), 2⁻¹] := by
    ext i; fin_cases i <;> simp [S, S₀, A]
  rw [hcol] at hiso
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hiso

/-- 7D.13 For a square matrix, the columns form an orthonormal list in {lit}`𝔽ⁿ` if and
only if the rows do. Rows and columns are read as vectors of {lit}`EuclideanSpace` —
that is where "orthonormal" gets its inner product — using {name}`Matrix.col` and
{name}`Matrix.row`. Under the hood this is {lit}`Qᴴ Q = I ⟺ Q Qᴴ = I`, the exchange
that lets {name}`Matrix.unitaryGroup` be defined by either equation and that condition
(e) of 7.53 relies on. -/
theorem exercise_7D_13 {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n 𝕜) :
    Orthonormal 𝕜 (fun j => (WithLp.toLp 2 (Q.col j) : EuclideanSpace 𝕜 n)) ↔
      Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (Q.row i) : EuclideanSpace 𝕜 n)) := by
  -- => this makes a unitary op for ℂ^n, then C*C = CC* = I as shown
  -- CC* which means the rows are also orthonormal
  -- <= apply => for transpose of C which changes the roles of col and rows.
  have key : ∀ C : Matrix n n 𝕜,
      Orthonormal 𝕜 (fun j => (WithLp.toLp 2 (C.col j) : EuclideanSpace 𝕜 n)) →
        Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (C.row i) : EuclideanSpace 𝕜 n)) := by
    intro C hC
    set b := EuclideanSpace.basisFun n 𝕜
    have hiso : Isometry (Matrix.toEuclideanLin C) := by
      rw [isometry_iff_orthonormal_image b (Matrix.toEuclideanLin C),
        orthonormal_image_iff_orthonormal_columns b b (Matrix.toEuclideanLin C),
        toMatrix_toEuclideanLin]
      exact hC
    have hU := (mem_unitaryGroup_iff_toEuclideanLin C).mpr
      ((mem_unitary_iff_isometry _).mpr hiso)
    exact (orthonormal_rows_iff C).mpr ((mem_unitaryGroup_iff_conjTranspose C).mp hU).2
  exact ⟨key Q, key Q.transpose⟩

/-- 7D.14 For a unit vector {lit}`v` and {lit}`b ∈ 𝔽` (with {lit}`dim V ≥ 2`), there
is a unitary {lit}`S` with {lit}`⟨Sv, v⟩ = b` iff {lit}`|b| ≤ 1`. -/
theorem exercise_7D_14 (h : 2 ≤ finrank 𝕜 V) (v : V) (hv : ‖v‖ = 1) (b : 𝕜) :
    (∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ ⟪v, S v⟫_𝕜 = b) ↔ ‖b‖ ≤ 1 := by
  -- => since unitary ‖Sv‖ = ‖v‖ = 1, then cauchy-schwarz to get ‖⟪Sv, v⟫‖ ≤ ‖Sv‖ * ‖v‖ ≤ 1
  -- <= pick an orthonormal basis {v, w, ...} and construct S accordingly
  --    rotate approriate degrees around v and w and keep rest identity
  --    in the basis v = (1, 0, ...)
  --    (sketch for ℝ) S can be constructed concretely as (cos θ sinθ; -sinθ cosθ),
  --    then ⟪Sv,v⟫ = cosθ, so if b ≤ 1, we can find approritate θ.
  --    this doesn't work for ℂ, but we can modify a bit
  --    c = √(1-|b|^2) (thus c is real) and S = (b c; -c conj b) (rest is I), trivially ⟪Sv,v⟫ = b.
  --    and columns of S are orthonormal
  --    1) col1 * conj col1 = |b|^2 + |c|^2 = 1
  --    2) col2 * conj col2 = |c|^2 + |b|^2 = 1
  --    3) ⟨(b, -c), (c, conj b)⟩ = bc - c * conj (conj b) = 0
  -- thus S is unitary
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hSv : ‖S v‖ = 1 := by
      rw [isometry_norm_map ((mem_unitary_iff_isometry S).mp hS) v, hv]
    calc ‖⟪v, S v⟫_𝕜‖ ≤ ‖v‖ * ‖S v‖ := LADR.Section_6A.cauchy_schwarz _ _
      _ = 1 := by rw [hSv, hv, one_mul]
  · intro hb
    classical
    -- extend v to an orthonormal basis (6.36); dim V ≥ 2 gives a second vector w
    have hs : Orthonormal 𝕜 ((↑) : ({v} : Set V) → V) :=
      ⟨fun i => by rw [show (i : V) = v from i.2]; exact hv,
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    obtain ⟨u, e, hsu, he⟩ := LADR.Section_6B.orthonormal_extends hs
    have hO : ∀ x y : u, ⟪(x : V), (y : V)⟫_𝕜 = if x = y then 1 else 0 := by
      have := e.orthonormal; rw [he] at this; exact orthonormal_iff_ite.mp this
    set vv : u := ⟨v, hsu rfl⟩
    have hcard : 1 < u.card := by
      have := Module.finrank_eq_card_basis e.toBasis
      simp only [Fintype.card_coe] at this
      omega
    obtain ⟨w, hwu, hwv⟩ := Finset.exists_mem_ne hcard v
    set ww : u := ⟨w, hwu⟩
    have hvw : vv ≠ ww := fun h => hwv (congrArg Subtype.val h).symm
    -- S v = b v - c w, S w = c v + (conj b) w, S fixes the other basis vectors
    set c : ℝ := √(1 - ‖b‖ ^ 2)
    have hc : (c : 𝕜) * c + starRingEnd 𝕜 b * b = 1 := by
      rw [← RCLike.ofReal_mul, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_add]
      have : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      rw [Real.mul_self_sqrt this]; simp
    let f : u → V := fun x =>
      if x = vv then b • (vv : V) - (c : 𝕜) • (ww : V)
      else if x = ww then (c : 𝕜) • (vv : V) + starRingEnd 𝕜 b • (ww : V)
      else x
    let S := e.toBasis.constr 𝕜 f
    have hSe : ∀ x, S (e x) = f x := fun x => by
      rw [← e.coe_toBasis, e.toBasis.constr_basis]
    have hfv : f vv = b • (vv : V) - (c : 𝕜) • (ww : V) := by simp only [f, ↓reduceIte]
    have hfw : f ww = (c : 𝕜) • (vv : V) + starRingEnd 𝕜 b • (ww : V) := by
      simp only [f, hvw.symm, ↓reduceIte]
    have hfo : ∀ x, x ≠ vv → x ≠ ww → f x = x := fun x h1 h2 => by
      simp only [f, h1, h2, ↓reduceIte]
    have h11 : ⟪(vv : V), (vv : V)⟫_𝕜 = 1 := by simp only [hO, ↓reduceIte]
    have h22 : ⟪(ww : V), (ww : V)⟫_𝕜 = 1 := by simp only [hO, ↓reduceIte]
    have hx0 : ∀ x y : u, x ≠ y → ⟪(x : V), (y : V)⟫_𝕜 = 0 := fun x y h => by
      simp only [hO, h, ↓reduceIte]
    have h12 := hx0 _ _ hvw
    have h21 := hx0 _ _ hvw.symm
    have hcr : starRingEnd 𝕜 (c : 𝕜) = c := RCLike.conj_ofReal c
    refine ⟨S, ?_, ?_⟩
    · -- unitary: the columns S eᵢ are orthonormal (7.53), case by case
      rw [mem_unitary_iff_orthonormal_image e S, orthonormal_iff_ite]
      intro x y
      rw [hSe, hSe]
      by_cases hx1 : x = vv
      · subst hx1
        by_cases hy1 : y = vv
        · subst hy1
          simp only [hfv, ↓reduceIte, inner_sub_left, inner_sub_right, inner_smul_left,
            inner_smul_right, h11, h12, h21, h22, hcr]
          linear_combination hc
        by_cases hy2 : y = ww
        · subst hy2
          simp only [hfv, hfw, hvw, ↓reduceIte, inner_sub_left, inner_add_right,
            inner_smul_left, inner_smul_right, h11, h12, h21, h22, hcr]
          ring
        simp only [hfv, hfo y hy1 hy2, Ne.symm hy1, ↓reduceIte, inner_sub_left,
          inner_smul_left, hx0 _ _ (Ne.symm hy1), hx0 _ _ (Ne.symm hy2)]
        ring
      by_cases hx2 : x = ww
      · subst hx2
        by_cases hy1 : y = vv
        · subst hy1
          simp only [hfv, hfw, hvw.symm, ↓reduceIte, inner_add_left, inner_sub_right,
            inner_smul_left, inner_smul_right, h11, h12, h21, h22, hcr, RCLike.conj_conj]
          ring
        by_cases hy2 : y = ww
        · subst hy2
          simp only [hfw, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, h11, h12, h21, h22, hcr, RCLike.conj_conj]
          linear_combination hc
        simp only [hfw, hfo y hy1 hy2, Ne.symm hy2, ↓reduceIte, inner_add_left,
          inner_smul_left, hx0 _ _ (Ne.symm hy1), hx0 _ _ (Ne.symm hy2)]
        ring
      rw [hfo x hx1 hx2]
      by_cases hy1 : y = vv
      · subst hy1
        simp only [hfv, hx1, ↓reduceIte, inner_sub_right, inner_smul_right, hx0 _ _ hx1,
          hx0 _ _ hx2]
        ring
      by_cases hy2 : y = ww
      · subst hy2
        simp only [hfw, hx2, ↓reduceIte, inner_add_right, inner_smul_right, hx0 _ _ hx1,
          hx0 _ _ hx2]
        ring
      rw [hfo y hy1 hy2, hO]
    · have h1 : S v = f vv := by rw [← hSe vv, show e vv = v from congrFun he vv]
      change ⟪(vv : V), S v⟫_𝕜 = b
      rw [h1, hfv, inner_sub_right, inner_smul_right, inner_smul_right, h11, h12]
      ring

/-- 7D.15 For unitary {lit}`T` with {lit}`T − I` invertible (inverse {lit}`TminusIinv`):
(a) {lit}`(T + I)(T − I)⁻¹` is skew. -/
theorem exercise_7D_15a (T : V →ₗ[𝕜] V) (hT : T ∈ unitary (V →ₗ[𝕜] V)) (TminusIinv : V →ₗ[𝕜] V)
    (hi1 : TminusIinv ∘ₗ (T - 1) = 1) (hi2 : (T - 1) ∘ₗ TminusIinv = 1) :
    ((T + 1) ∘ₗ TminusIinv)∗ = -((T + 1) ∘ₗ TminusIinv) := by
  -- ((T+1)(T-I)⁻¹)∗ = (T∗ - 1)⁻¹(T∗ + 1) = (T⁻¹ - 1)⁻¹(T⁻¹ + 1)
  -- = (T⁻¹ - 1)⁻¹T^⁻¹T(T⁻¹ + 1) = (1 - T)⁻¹(1 + T) =
  -- = -(T - 1)⁻¹(T + 1)
  -- we are done as long as (T + 1) and (T - 1)⁻¹ commute
  -- let T - 1 = A, then we want to show A^-1 commutes with A + 2
  -- but A^-1 commutes with A (since both are powers of A) and I commutes with everything.
  obtain ⟨hTT, hTT'⟩ := (mem_unitary_iff_adjoint T).mp hT
  set B := TminusIinv
  rw [← Module.End.mul_eq_comp] at hi1 hi2 hTT hTT' ⊢
  -- ((T - 1)⁻¹)∗ = (T∗ - 1)⁻¹
  have hB : B∗ * (T∗ - 1) = 1 := by
    have hsub : (T - 1)∗ = T∗ - 1 := by rw [map_sub, LADR.Section_7A.adjoint_one]
    rw [← hsub, Module.End.mul_eq_comp, ← LADR.Section_7A.adjoint_comp,
      ← Module.End.mul_eq_comp, hi2, LADR.Section_7A.adjoint_one]
  -- ((T+1)(T-1)⁻¹)∗ = (T∗ - 1)⁻¹(T∗ + 1)
  have hX : ((T + 1) * B)∗ = B∗ * (T∗ + 1) := by
    rw [Module.End.mul_eq_comp, LADR.Section_7A.adjoint_comp, LADR.Section_7A.adjoint_add,
      LADR.Section_7A.adjoint_one, Module.End.mul_eq_comp]
  -- (T∗ - 1)⁻¹T∗ = (T(T∗ - 1))⁻¹ = (1 - T)⁻¹ = -(T - 1)⁻¹
  have hBT : B∗ * T∗ = -B := by
    have hl : B∗ * T∗ * (1 - T) = 1 := by
      rw [mul_assoc, mul_sub, mul_one, hTT, hB]
    have hr : (1 - T) * -B = 1 := by
      rw [show (1 - T) * -B = (T - 1) * B by noncomm_ring, hi2]
    calc B∗ * T∗ = B∗ * T∗ * ((1 - T) * -B) := by rw [hr, mul_one]
      _ = -B := by rw [← mul_assoc, hl, one_mul]
  -- A = T - 1: A⁻¹ commutes with A + 2 = T + 1
  have hcomm : B * (T + 1) = (T + 1) * B := by
    have hA : T + 1 = (T - 1) + 2 := by
      rw [← one_add_one_eq_two]; abel
    rw [hA, mul_add, add_mul, hi1, hi2, mul_two, two_mul]
  calc ((T + 1) * B)∗ = B∗ * (T∗ + 1) := hX
    _ = B∗ * T∗ * (T * (T∗ + 1)) := by rw [← mul_assoc, mul_assoc (B∗), hTT, mul_one]
    _ = -B * (T + 1) := by rw [hBT, mul_add, hTT', mul_one, add_comm]
    _ = -((T + 1) * B) := by rw [neg_mul, hcomm]

/-- 7D.15 (b) Over {lit}`ℂ`, {lit}`i(T + I)(T − I)⁻¹` is self-adjoint. -/
theorem exercise_7D_15b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : T ∈ unitary (E →ₗ[ℂ] E)) (Tinv : E →ₗ[ℂ] E)
    (hi1 : Tinv ∘ₗ (T - 1) = 1) (hi2 : (T - 1) ∘ₗ Tinv = 1) :
    LinearMap.IsSymmetric (Complex.I • ((T + 1) ∘ₗ Tinv)) := by
  -- use a) and conj i = -i, to undo the - sign of the screw and get a self-adjoint operator
  rw [LADR.Section_7A.isSelfAdjoint_iff, LADR.Section_7A.adjoint_smul,
    exercise_7D_15a T hT Tinv hi1 hi2, Complex.conj_I, smul_neg, neg_smul, neg_neg]

/-- 7D.16 (first step) Over {lit}`ℂ`, we need to show that for self-adjoint {lit}`T`
  the operator {lit}`T − iI` is invertible. -/
theorem exercise_7D_16_isUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : LinearMap.IsSymmetric T) :
    IsUnit (T - Complex.I • (1 : E →ₗ[ℂ] E)) := by
  -- if T - i is not invertable, then i is an eigenvalue of T,
  -- but we proved that self-adjoint operators have only real eigenvalues
  -- (injective ⟺ invertible in finite dimensions, 3.65)
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have hTv : T v = Complex.I • v := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hv
    exact hv
  have hI := LADR.Section_7A.eigenvalue_real T hT
    (Module.End.hasEigenvalue_iff_exists.mpr ⟨v, hne, hTv⟩)
  rw [Complex.conj_I] at hI
  have := congrArg Complex.im hI
  norm_num at this

/-- 7D.16 Over {lit}`ℂ`, for self-adjoint {lit}`T`, {lit}`(T + iI)(T − iI)⁻¹` is
unitary and {lit}`1` is not an eigenvalue of it. The inverse {lit}`(T − iI)⁻¹` is the
one provided by {name}`exercise_7D_16_isUnit`, in the ring {lit}`ℒ(E)` (composition as
multiplication). -/
theorem exercise_7D_16 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : LinearMap.IsSymmetric T) :
    let S := (T + Complex.I • 1) * ↑(exercise_7D_16_isUnit T hT).unit⁻¹
    S ∈ unitary (E →ₗ[ℂ] E) ∧ ¬ HasEigenvalue S 1 := by
  -- ((T + iI)(T - iI)⁻¹)∗ = ((T - iI)⁻¹)∗ (T + iI)∗ = (T + iI)⁻¹ (T - iI)
  -- then ((T + iI)(T - iI)⁻¹)∗ ((T + iI)(T - iI)⁻¹) =
  -- = (T + iI)⁻¹ (T - iI) (T + iI) (T - iI)⁻¹ = 1 (since (T - iI) (T + iI) commute as polynomials in T)
  -- so S is unitary.
  -- assume v is eigenvector of S with eigenvalue 1
  -- then (T + iI)(T - iI)⁻¹ v = v
  -- so (T + iI) v = (T - iI) v (using T - iI and T + iI commute as polys in T)
  -- i v = - i v, which can only happen when v = 0, a contraction.
  intro S
  set hU := exercise_7D_16_isUnit T hT
  set A := T - Complex.I • (1 : E →ₗ[ℂ] E)
  set P := T + Complex.I • (1 : E →ₗ[ℂ] E)
  set Ai : E →ₗ[ℂ] E := ↑hU.unit⁻¹
  have hAAi : A * Ai = 1 := hU.mul_val_inv
  have hAiA : Ai * A = 1 := hU.val_inv_mul
  have hTs : T∗ = T := (LADR.Section_7A.isSelfAdjoint_iff T).mp hT
  -- (T - iI)∗ = T + iI and (T + iI)∗ = T - iI
  have hA' : A∗ = P := by
    rw [map_sub, LADR.Section_7A.adjoint_smul, LADR.Section_7A.adjoint_one, hTs,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hP' : P∗ = A := by
    rw [map_add, LADR.Section_7A.adjoint_smul, LADR.Section_7A.adjoint_one, hTs,
      Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  -- ((T - iI)⁻¹)∗ = (T + iI)⁻¹
  have hAiP : Ai∗ * P = 1 := by
    rw [← hA', Module.End.mul_eq_comp, ← LADR.Section_7A.adjoint_comp,
      ← Module.End.mul_eq_comp, hAAi, LADR.Section_7A.adjoint_one]
  -- T - iI and T + iI commute (polynomials in T)
  have hAP : A * P = P * A := by
    simp only [A, P, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  -- (T - iI)⁻¹ commutes with T + iI = (T - iI) + 2iI
  have hAiP' : Ai * P = P * Ai := by
    have hPA : P = A + (2 * Complex.I) • 1 := by
      simp only [A, P, mul_smul, two_smul]; abel
    rw [hPA, mul_add, add_mul, hAiA, hAAi, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hS : S = P * Ai := rfl
  constructor
  · -- S∗S = (T + iI)⁻¹(T - iI)(T + iI)(T - iI)⁻¹ = 1
    have hSS : S∗ * S = 1 := by
      have hSa : S∗ = Ai∗ * A := by
        rw [hS, Module.End.mul_eq_comp, LADR.Section_7A.adjoint_comp, hP',
          ← Module.End.mul_eq_comp]
      rw [hSa, hS, mul_assoc, ← mul_assoc A, hAP, mul_assoc P, hAAi, mul_one, hAiP]
    -- in finite dimensions a one-sided inverse is two-sided (3.68)
    have h1 : S∗ ∘ₗ S = 1 := hSS
    exact (mem_unitary_iff_adjoint S).mpr
      ⟨h1, (LADR.Section_3D.mul_eq_id_iff_mul_eq_id rfl S∗ S).mp h1⟩
  · rintro hev
    obtain ⟨v, hv, hSv⟩ := Module.End.hasEigenvalue_iff_exists.mp hev
    rw [one_smul, hS, ← hAiP'] at hSv
    -- (T + iI) v = (T - iI) v
    have hPA : P v = A v := by
      have := congrArg A hSv
      rwa [Module.End.mul_apply, ← Module.End.mul_apply A, hAAi, Module.End.one_apply] at this
    -- i v = - i v, so v = 0
    have h2 : (2 * Complex.I) • v = 0 := by
      have : P v - A v = 0 := sub_eq_zero.mpr hPA
      simp only [A, P, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply] at this
      rw [mul_smul, two_smul, ← this]; abel
    exact hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-! 7D.17 asks to explain why the characterizations of unitary matrices in 7.57 hold. It is
a straightforward application of 7D.13 — the columns-versus-rows exchange
{lit}`Q* Q = I ⟺ Q Q* = I` is the only ingredient not already in the text — so no separate
statement is left here: 7.57 is proved above as
{name}`LADR.Section_7D.tfae_mem_unitaryGroup`, and the exchange itself is
{name}`LADR.Section_7D.exercise_7D_13`. -/

/-- 7D.18 A real symmetric matrix is orthogonally diagonalizable: there is a real
unitary {lit}`Q` with {lit}`Q* A Q` diagonal. -/
theorem exercise_7D_18 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.transpose = A) :
    ∃ Q : Matrix n n ℝ, Q ∈ Matrix.unitaryGroup n ℝ ∧ Matrix.IsDiag (Qᴴ * A * Q) := by
  -- construct a real vector space transformation corresponding to A with the standart basis.
  -- then it is self-adjoint by transpose symmetry. Using spectral theorem
  -- there is an orthonormal basis of eigenvectors ei, under which A is diagonal.
  -- so Q is the change of basis matrix corresponding for going from ei to the standard basis to the eigenbasis.
  -- and Q* is the inverse. Change of basis matrices for orthonormal bases are unitary.
  set std := EuclideanSpace.basisFun n ℝ
  set T := Matrix.toEuclideanLin A
  -- T is self-adjoint: M(T∗) = M(T)ᴴ = Aᵀ = A = M(T) (7.9)
  have hT : T.IsSymmetric := by
    rw [LADR.Section_7A.isSelfAdjoint_iff]
    apply (LinearMap.toMatrix std.toBasis std.toBasis).injective
    rw [LADR.Section_7A.toMatrix_adjoint_eq_conjTranspose std std, toMatrix_toEuclideanLin,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  -- real spectral theorem (7.29): an orthonormal eigenbasis, reindexed by n
  obtain ⟨m, e₀, he₀⟩ := LADR.Section_7B.spectral_orthonormal_eigenbasis T hT
  have hm : Fintype.card n = m := by
    have h1 := Module.finrank_eq_card_basis e₀.toBasis
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    exact h1
  set e := e₀.reindex (Fintype.equivFinOfCardEq hm).symm
  have he : ∀ j, ∃ μ : ℝ, T (e j) = μ • e j := fun j => by
    obtain ⟨μ, hμ⟩ := he₀ ((Fintype.equivFinOfCardEq hm) j)
    exact ⟨μ, by rw [e₀.reindex_apply, Equiv.symm_symm]; exact hμ.apply_eq_smul⟩
  -- Q: the change of basis matrix whose columns are the eᵢ
  set Q := std.toBasis.toMatrix e.toBasis
  have hcol : ∀ j, (WithLp.toLp 2 (Q.col j) : EuclideanSpace ℝ n) = e j := fun j => by
    ext i; simp [Q, std, Module.Basis.toMatrix_apply]
  -- Q has orthonormal columns, so it is unitary (7.57)
  have hQ : Q ∈ Matrix.unitaryGroup n ℝ := by
    refine ((tfae_mem_unitaryGroup Q).out 1 4).mp ?_
    simp only [hcol]
    exact e.orthonormal
  refine ⟨Q, hQ, ?_⟩
  -- Q* = Q⁻¹ is the change of basis matrix back
  have hQinv : Qᴴ = e.toBasis.toMatrix std.toBasis := by
    have h1 := ((mem_unitaryGroup_iff_conjTranspose Q).mp hQ).1
    calc Qᴴ = Qᴴ * (Q * e.toBasis.toMatrix std.toBasis) := by
          rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one]
      _ = e.toBasis.toMatrix std.toBasis := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  -- Q⁻¹ A Q = M(T, e) (3.84), which is diagonal
  have hAT : A = LinearMap.toMatrix std.toBasis std.toBasis T :=
    (toMatrix_toEuclideanLin A).symm
  rw [hQinv, hAT, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  intro i j hij
  obtain ⟨μ, hμ⟩ := he j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hμ, map_smul]
  simp [Ne.symm hij]

/-- The discrete Fourier transform of 7D.19:
{lit}`(ℱ z)ⱼ = n^(-1/2) ∑ₘ zₘ e^(−2πijm/n)`, with {lit}`ℂⁿ` indexed by
{lit}`0, …, n−1` as Axler does. Extracted as a predicate because 7D.19 has three parts
about the same operator. -/
def IsDFT {n : ℕ} (F : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) : Prop :=
  ∀ (z : EuclideanSpace ℂ (Fin n)) (j : Fin n),
    F z j = (1 / Real.sqrt n : ℂ) *
      ∑ m : Fin n, z m *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (n : ℂ))

/-- 7D.19 (a) The discrete Fourier transform {lit}`ℱ` on {lit}`ℂⁿ` is a unitary
operator. -/
theorem exercise_7D_19a {n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (hF : IsDFT F) :
    F ∈ unitary (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
  -- set ω_n = e^(2πi/n)
  -- rewriting the definition of F as a matrix operation since it is linear
  -- one sees that F_ij = (1 / √n) * ω_n^(-i*j)
  -- then we can check orthonormality of the columns to verify unitarity.
  -- 1) normality of col i - ∑_j |F_ij|^2 = ∑_j |ω_n^(-i*j)|²/n = n/n = 1
  --    since all integer powers of roots of unity have norm 1
  -- 2) ⟪col i, col k⟫ = ∑_j F_ji * conj(F_jk) = ∑_j ω_n^(-i*j) * conj(ω_n^(-k*j)) / n =
  --    = ∑_j ω_n^(-i*j) * ω_n^(k*j) / n = ∑_j ω_n^((k-i)*j) / n
  --    = if i = k then the sum collapses to n / n = 1
  --    otherwise set z = ω_n^(k-i) which is some other root of unity
  --    then ∑_j z^j / n = (1 - z^n) / (1 - z) / n = 0 / (1 - z) / n = 0
  set b := EuclideanSpace.basisFun (Fin n) ℂ
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the columns: F_jk = (1 / √n) * ω_n^(-j*k)
  have hcol : ∀ k j, F (b k) j = (1 / Real.sqrt n : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
    intro k j
    rw [hF]
    simp [b]
  rw [mem_unitary_iff_orthonormal_image b F, orthonormal_iff_ite]
  intro i k
  -- the terms of ⟪col i, col k⟫ are z^j / n with z = ω_n^(i-k)
  set z := Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) - k) / n)
  have hterm : ∀ j : Fin n,
      starRingEnd ℂ (F (b i) j) * F (b k) j = z ^ (j : ℕ) / n := by
    intro j
    rw [hcol, hcol, map_mul, ← Complex.exp_conj, ← Complex.exp_nat_mul]
    have hs : starRingEnd ℂ (1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ)) = 1 / n := by
      rw [map_div₀, map_one, Complex.conj_ofReal, div_mul_div_comm, one_mul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [mul_mul_mul_comm, hs, ← Complex.exp_add, one_div, inv_mul_eq_div]
    congr 2
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  have hinner : ⟪F (b i), F (b k)⟫_ℂ = (∑ j ∈ Finset.range n, z ^ j) / n := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (hterm j), ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
  rw [hinner]
  split_ifs with hik
  · -- i = k: the sum collapses to n / n = 1
    subst hik
    have hz : z = 1 := by simp [z]
    simp [hz, hn']
  · -- z ≠ 1 and z^n = 1, so the geometric sum vanishes
    have hz1 : z ≠ 1 := by
      -- z = ω_n^(i-k) with 0 < |i - k| < n
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hc : ((i : ℤ) - k : ℤ) = m * n := by
        have h2 : ((i : ℂ) - k) = m * n := by
          field_simp at hm
          linear_combination hm
        exact_mod_cast h2
      have hi := i.isLt
      have hk := k.isLt
      have hne : (i : ℤ) ≠ k := fun h => hik (Fin.ext (by exact_mod_cast h))
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · nlinarith
      · subst hm0; simp at hc; omega
      · nlinarith
    have hzn : z ^ n = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(i : ℤ) - k, ?_⟩
      push_cast
      field_simp
    rw [geom_sum_eq hz1, hzn, sub_self, zero_div, zero_div]

/-- 7D.19 (b) {lit}`ℱ⁻¹(z₀, …, z_{n−1}) = ℱ(zₙ, z_{n−1}, …, z₁)` where {lit}`zₙ = z₀`.
The reversal is {lit}`j ↦ z (-j)` in {lit}`Fin n` arithmetic
({name}`Fin.instInvolutiveNeg`), which is {lit}`z 0 = zₙ` at {lit}`j = 0` and
{lit}`z (n − j)` otherwise — exactly Axler's list. The inverse {lit}`ℱ⁻¹` is the one
provided by (a), {name}`exercise_7D_19a`: a unitary operator is invertible, in the ring
{lit}`ℒ(ℂⁿ)` (composition as multiplication). -/
theorem exercise_7D_19b {n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (hF : IsDFT F)
    (z : EuclideanSpace ℂ (Fin n)) :
    let Finv : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      ↑(Unitary.isUnit_coe (U := ⟨F, exercise_7D_19a hn F hF⟩)).unit⁻¹
    Finv z = F (WithLp.toLp 2 fun j => z (-j)) := by
  -- since we showed unitary, the inverse is given by the conj transpose
  -- F⁻¹ij = conj Fji = 1/√n * ω_n^(ij)
  -- then F⁻¹ z_i = ∑_j F⁻¹ij z_j = 1/√n ∑_j z_j ω_n^(ij)
  -- on the other side, with (Rz)_m = z_{-m} the reversal, since z_n^n = 1
  -- F(Rz)_i = 1/√n ∑_m z_{-m} ω_n^(-im); substitute j = -m (a bijection of Fin n):
  -- = 1/√n ∑_j z_j ω_n^(ij) = F⁻¹ z_i   (ω_n^n = 1, so exponents work mod n)
  intro Finv
  have hFu := exercise_7D_19a hn F hF
  have h2 : F * F∗ = 1 := ((mem_unitary_iff_adjoint F).mp hFu).2
  -- since F is unitary, the inverse is the adjoint (conj transpose)
  have hinv : Finv = F∗ := by
    have hl : Finv * F = 1 := (Unitary.isUnit_coe (U := ⟨F, hFu⟩)).val_inv_mul
    calc Finv = Finv * (F * F∗) := by rw [h2, mul_one]
      _ = F∗ := by rw [← mul_assoc, hl, one_mul]
  rw [hinv]
  set b := EuclideanSpace.basisFun (Fin n) ℂ
  have hcol : ∀ k j, F (b k) j = (1 / Real.sqrt n : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
    intro k j
    rw [hF]
    simp [b]
  ext i
  -- F⁻¹ z_i = 1/√n ∑_j z_j ω_n^(ij)
  have hL : (F∗ z) i = (1 / Real.sqrt n : ℂ) *
      ∑ j, z j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (i : ℂ) / n) := by
    have hi : (F∗ z) i = ⟪b i, F∗ z⟫_ℂ := by
      simp [b, EuclideanSpace.inner_single_left]
    rw [hi, ← LADR.Section_7A.adjoint_inner, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply, hcol, map_mul, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_one, Complex.conj_ofReal,
      Complex.conj_I, map_natCast]
    ring_nf
  -- F(Rz)_i: substitute j = -m
  rw [hL, hF]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun j => ?_
  simp only [Equiv.neg_apply, neg_neg]
  congr 1
  -- ω_n^(-i(-j)) = ω_n^(ij): (-j) + j is a multiple of n
  obtain ⟨c, hc⟩ : n ∣ ((-j : Fin n) : ℕ) + j := by
    rw [Fin.val_neg']
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel j.isLt.le, Nat.mod_self]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(i : ℤ) * c, ?_⟩
  have hc' : (((-j : Fin n) : ℕ) : ℂ) = n * c - j := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hc
  rw [hc']
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

/-- 7D.19 (c) {lit}`ℱ⁴ = I`. -/
theorem exercise_7D_19c {n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (hF : IsDFT F) :
    F ∘ₗ F ∘ₗ F ∘ₗ F = 1 := by
  -- Let Rzᵢ = z_{-i mod n}, note R² = I
  -- Then F⁻¹ = FR by b), thus F^2 = F(F⁻¹R) = R
  -- so F^4 = RR = I
  set E := EuclideanSpace ℂ (Fin n)
  -- R z = (z_{-i mod n})_i, and R² = I
  let R : E → E := fun z => WithLp.toLp 2 fun j => z (-j)
  have hRR : ∀ z, R (R z) = z := fun z => by ext i; simp [R]
  -- F⁻¹, the inverse from a), with F F⁻¹ = I
  have hU := Unitary.isUnit_coe (U := ⟨F, exercise_7D_19a hn F hF⟩)
  have hFFinv : ∀ v, F ((↑hU.unit⁻¹ : E →ₗ[ℂ] E) v) = v := fun v =>
    congrArg (fun T : E →ₗ[ℂ] E => T v) hU.mul_val_inv
  -- F = F⁻¹R by b), so F² = F(F⁻¹R) = R
  have hF2 : ∀ z, F (F z) = R z := fun z => by
    have hb : (↑hU.unit⁻¹ : E →ₗ[ℂ] E) (R z) = F (R (R z)) := exercise_7D_19b hn F hF (R z)
    rw [hRR] at hb
    rw [← hb, hFFinv]
  -- F⁴ = RR = I
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, hF2, hRR, Module.End.one_apply]

/-- 7D.20 A square matrix with linearly independent columns has unique matrices
{lit}`R` lower triangular with only positive numbers on its diagonal and {lit}`Q`
unitary with {lit}`A = RQ` (the {lit}`RQ` variant of 7.58). -/
theorem exercise_7D_20 {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜)
    (hA : LinearIndependent 𝕜 A.col) :
    ∃! RQ : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜,
      RQ.1.IsLowerTriangular ∧
        (∀ i, 0 < RQ.1 i i) ∧
        RQ.2 ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧ A = RQ.1 * RQ.2 := by
  -- A∗ also has linearly independent columns (one way to see this is that
  -- A∗ is invertable iff A is invertable, and LI columsn imply full rank)
  -- Apply QR to A∗ to get A∗ = QR with Q unitary and R upper triangular with positive diagonal
  -- taking ∗ we get A = R∗ Q∗
  -- but (Q∗ is also unitary, since Q is) and R∗ is lower triangular with positive diagonal
  -- since R is upper triangular with positive diagonal.
  -- for uniqueness, assume we have two such decompositions A = R₁Q₁ = R₂Q₂
  -- then by taking ∗, we arrive at two QR decompositions of A∗, which are unique.
  -- ∗ swaps upper and lower triangular, keeps unitary, and keeps a positive diagonal
  have hlow : ∀ M : Matrix (Fin N) (Fin N) 𝕜, M.BlockTriangular id → Mᴴ.IsLowerTriangular :=
    fun M hM i j hij => by
      rw [Matrix.conjTranspose_apply, hM (OrderDual.toDual_lt_toDual.mp hij), star_zero]
  have hup : ∀ M : Matrix (Fin N) (Fin N) 𝕜, M.IsLowerTriangular → Mᴴ.BlockTriangular id :=
    fun M hM i j hij => by
      rw [Matrix.conjTranspose_apply,
        hM (show OrderDual.toDual i < OrderDual.toDual j from OrderDual.toDual_lt_toDual.mpr hij),
        star_zero]
  have hdiag : ∀ M : Matrix (Fin N) (Fin N) 𝕜, (∀ i, 0 < M i i) → ∀ i, 0 < Mᴴ i i :=
    fun M hM i => by
      rw [Matrix.conjTranspose_apply, RCLike.star_def,
        RCLike.conj_eq_iff_im.mpr (RCLike.pos_iff.mp (hM i)).2]
      exact hM i
  have hunit : ∀ Q : Matrix (Fin N) (Fin N) 𝕜, Q ∈ Matrix.unitaryGroup (Fin N) 𝕜 →
      Qᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := fun Q hQ => by
    obtain ⟨h1, h2⟩ := (mem_unitaryGroup_iff_conjTranspose Q).mp hQ
    rw [mem_unitaryGroup_iff_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact ⟨h2, h1⟩
  -- A∗ has linearly independent columns: A is invertible, hence so is A∗
  have hA' : LinearIndependent 𝕜 Aᴴ.col := by
    rw [Matrix.linearIndependent_col_iff_isUnit] at hA ⊢
    exact (Matrix.isUnit_conjTranspose A).mpr hA
  -- A∗ = QR, so A = R∗Q∗
  obtain ⟨Q, R, hQ, hRt, hRd, hAQR⟩ := QR_factorization Aᴴ hA'
  refine ⟨(Rᴴ, Qᴴ), ⟨hlow R hRt, hdiag R hRd, hunit Q hQ, ?_⟩, ?_⟩
  · rw [← Matrix.conjTranspose_mul, ← hAQR, Matrix.conjTranspose_conjTranspose]
  · -- uniqueness: A = R'Q' gives the QR factorization A∗ = Q'∗R'∗
    rintro ⟨R', Q'⟩ ⟨hR't, hR'd, hQ', hA'eq⟩
    obtain ⟨h1, h2⟩ := QR_unique Aᴴ Q'ᴴ R'ᴴ Q R hA' (hunit Q' hQ') (hup R' hR't)
      (hdiag R' hR'd) (by rw [hA'eq, Matrix.conjTranspose_mul]) hQ hRt hRd hAQR
    rw [Prod.mk.injEq, ← h1, ← h2, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact ⟨rfl, rfl⟩

end LADR.Section_7D
