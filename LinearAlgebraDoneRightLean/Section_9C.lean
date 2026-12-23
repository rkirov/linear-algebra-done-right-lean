module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_3D
public import LinearAlgebraDoneRightLean.Section_3F
public import LinearAlgebraDoneRightLean.Section_5A
public import LinearAlgebraDoneRightLean.Section_5C
public import LinearAlgebraDoneRightLean.Section_7C
public import LinearAlgebraDoneRightLean.Section_7D
public import LinearAlgebraDoneRightLean.Section_7E
public import LinearAlgebraDoneRightLean.Section_7F
public import LinearAlgebraDoneRightLean.Section_8B
public import LinearAlgebraDoneRightLean.Section_8D
public import LinearAlgebraDoneRightLean.Section_9B
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 9C: Determinants

The determinant is mathlib's {name}`LinearMap.det` (operators) and {name}`Matrix.det`
(matrices). Axler's definition 9.41 is proved for it as {lit}`altCompOp_eq_det_smul`
and {lit}`eq_det_of_altCompOp_eq_smul`; the rest of the section follows from those as
in the book.
-/

@[expose] public section

namespace LADR.Section_9C

open Module (Finite finrank)
open Module.End (HasEigenvalue HasEigenvector)
open Polynomial (X C)
open Equiv (Perm swap)
open LADR.Section_2B (IsBasis isBasis_stdBasis)
open LADR.Section_3C (matrixOf matrixOf_apply)
open LADR.Section_3D (IsInvertible)
open LADR.Section_5C (IsUpperTriangular)
open LADR.Section_8B (eigenvalues)
open LADR.Section_9B (dualForm dualForm_apply_self alternating_formula exists_alternating_ne_zero
  map_ne_zero_iff_linearIndependent)
open scoped LADR InnerProductSpace ComplexConjugate

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Defining the Determinant -/

/-- 9.40 Definition: {lit}`α_T`. For {lit}`T ∈ ℒ(V)`, the linear map {lit}`α ↦ α_T` of
{lit}`V⁽ᵐ⁾_alt` to itself with {lit}`α_T(v₁, …, vₘ) = α(Tv₁, …, Tvₘ)`. -/
def altCompOp {m : ℕ} (T : V →ₗ[F] V) : (V [⋀^Fin m]→ₗ[F] F) →ₗ[F] (V [⋀^Fin m]→ₗ[F] F) where
  toFun α := α.compLinearMap T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem altCompOp_apply {m : ℕ} (T : V →ₗ[F] V) (α : V [⋀^Fin m]→ₗ[F] F)
    (v : Fin m → V) : altCompOp T α v = α fun k => T (v k) := rfl

/-- 9.41 Definition: determinant of an operator. mathlib's {name}`LinearMap.det`
satisfies Axler's defining equation {lit}`α_T = (det T) α` for all
{lit}`α ∈ V⁽ⁿ⁾_alt`, {lit}`n = dim V`. -/
theorem altCompOp_eq_det_smul [Finite F V] {n : ℕ} (hn : n = finrank F V) (T : V →ₗ[F] V)
    (α : V [⋀^Fin n]→ₗ[F] F) : altCompOp T α = LinearMap.det T • α := by
  subst hn
  let e := Module.finBasis F V
  rw [AlternatingMap.eq_smul_basis_det (e := e) α, map_smul, smul_comm]
  congr 1
  ext v
  exact e.det_comp T v

/-- 9.41 evaluated at a list: {lit}`α(Tv₁, …, Tvₙ) = (det T) α(v₁, …, vₙ)`. -/
theorem map_op_eq_det_mul [Finite F V] {n : ℕ} (hn : n = finrank F V) (T : V →ₗ[F] V)
    (α : V [⋀^Fin n]→ₗ[F] F) (v : Fin n → V) :
    α (fun k => T (v k)) = LinearMap.det T * α v :=
  DFunLike.congr_fun (altCompOp_eq_det_smul hn T α) v

/-- 9.41 {lit}`det T` is the unique such number; since {lit}`dim V⁽ⁿ⁾_alt = 1`, one
nonzero {lit}`α` already determines it. -/
theorem eq_det_of_altCompOp_eq_smul [Finite F V] {n : ℕ} (hn : n = finrank F V)
    (T : V →ₗ[F] V) {α : V [⋀^Fin n]→ₗ[F] F} (hα : α ≠ 0) {c : F}
    (h : altCompOp T α = c • α) : LinearMap.det T = c :=
  smul_left_injective F hα ((altCompOp_eq_det_smul hn T α).symm.trans h)

/-! 9.42 Example: determinants of operators. -/

/-- 9.42, third bullet: {lit}`det(λT) = λⁿ det T`. -/
@[avoiding LinearMap.det_smul]
theorem det_smul [Finite F V] (γ : F) (T : V →ₗ[F] V) :
    LinearMap.det (γ • T) = γ ^ finrank F V * LinearMap.det T := by
  obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) rfl
  refine eq_det_of_altCompOp_eq_smul rfl _ hα (AlternatingMap.ext fun v => ?_)
  have h : altCompOp (γ • T) α v = (∏ _k : Fin (finrank F V), γ) • α fun k => T (v k) :=
    α.toMultilinearMap.map_smul_univ (fun _ => γ) fun k => T (v k)
  rw [h, map_op_eq_det_mul rfl, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- 9.42, first bullet: {lit}`det I = 1`, because {lit}`α_I = α`. -/
@[avoiding LinearMap.det_id]
theorem det_id [Finite F V] : LinearMap.det (LinearMap.id : V →ₗ[F] V) = 1 := by
  obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) rfl
  exact eq_det_of_altCompOp_eq_smul rfl _ hα (AlternatingMap.ext fun v => (one_mul (α v)).symm)

/-- 9.42, second bullet: {lit}`det(λI) = λⁿ`. -/
theorem det_smul_id [Finite F V] (γ : F) :
    LinearMap.det (γ • LinearMap.id : V →ₗ[F] V) = γ ^ finrank F V := by
  rw [det_smul, det_id, mul_one]

/-- 9.42, fourth bullet: if {lit}`V` has a basis {lit}`e₁, …, eₙ` of eigenvectors of
{lit}`T`, with eigenvalues {lit}`λ₁, …, λₙ`, then {lit}`det T = λ₁ ⋯ λₙ`. -/
theorem det_eq_prod_of_apply_eq_smul {n : ℕ} (e : Module.Basis (Fin n) F V) (T : V →ₗ[F] V)
    (γ : Fin n → F) (hT : ∀ k, T (e k) = γ k • e k) : LinearMap.det T = ∏ k, γ k := by
  have : Finite F V := Module.Finite.of_basis e
  have hn : n = finrank F V := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) hn
  have he := (map_ne_zero_iff_linearIndependent hn α hα e).mpr e.linearIndependent
  refine mul_right_cancel₀ he ?_
  rw [← map_op_eq_det_mul hn T α e, funext hT]
  exact α.toMultilinearMap.map_smul_univ γ e

/-- 9.43 Definition: {lit}`det A = det T`, where {lit}`T ∈ ℒ(Fⁿ)` is the operator whose
matrix with respect to the standard basis is {lit}`A`. mathlib's {name}`Matrix.det` is
defined by the formula 9.46 and satisfies this. -/
theorem det_eq_det_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det = LinearMap.det (Matrix.toLin' A) :=
  (LinearMap.det_toLin' A).symm

/-! 9.44 Example: determinants of matrices. -/

/-- 9.44, first bullet: the determinant of the identity matrix is {lit}`1`. -/
example {n : ℕ} : (1 : Matrix (Fin n) (Fin n) F).det = 1 := by
  rw [det_eq_det_toLin', Matrix.toLin'_one, det_id]

/-- 9.44, second bullet: the determinant of a diagonal matrix is the product of its
diagonal entries. -/
example {n : ℕ} (d : Fin n → F) : (Matrix.diagonal d).det = ∏ k, d k := by
  rw [det_eq_det_toLin']
  refine det_eq_prod_of_apply_eq_smul (Pi.basisFun F (Fin n)) _ d fun k => ?_
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.diagonal_mulVec_single, mul_one,
    ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The alternating {lit}`n`-linear form on {lit}`Fⁿ` that is {lit}`1` on the standard
basis (9.38). By 9.45 it is {lit}`v₁, …, vₙ ↦ det(v₁ ⋯ vₙ)`. -/
def detColumns (F : Type*) [Field F] (n : ℕ) : (Fin n → F) [⋀^Fin n]→ₗ[F] F :=
  dualForm fun j => LinearMap.proj j

theorem detColumns_stdBasis (n : ℕ) :
    detColumns F n (fun k => Pi.single k 1) = 1 :=
  dualForm_apply_self _ _ fun j k => by rw [LinearMap.proj_apply, Pi.single_apply]

/-- 9.45 Determinant is an alternating multilinear form: the map taking {lit}`v₁, …, vₙ`
to the determinant of the matrix with those columns is the alternating form
{name}`detColumns`. With {lit}`Teₖ = vₖ`,
{lit}`det(v₁ ⋯ vₙ) = (det T) α(e₁, …, eₙ) = α(Te₁, …, Teₙ) = α(v₁, …, vₙ)`. -/
theorem detColumns_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    detColumns F n A.col = A.det := by
  have hn : n = finrank F (Fin n → F) := (Module.finrank_fin_fun F).symm
  rw [det_eq_det_toLin', ← mul_one (LinearMap.det _), ← detColumns_stdBasis (F := F) n,
    ← map_op_eq_det_mul hn]
  congr 1
  funext k
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]

/-- 9.46 Formula for the determinant of a matrix:
{lit}`det A = ∑ (sign(j₁, …, jₙ)) A_{j₁,1} ⋯ A_{jₙ,n}`, by 9.36 with the standard
basis. -/
@[avoiding Matrix.det_apply]
theorem det_eq_sum_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det = ∑ σ : Perm (Fin n), Perm.sign σ • ∏ k, A (σ k) k := by
  rw [← detColumns_apply, alternating_formula _ (fun k => Pi.single k 1) A.col A fun k => ?_,
    detColumns_stdBasis, one_mul]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-! 9.47 Example: explicit formula for determinant. -/

example (A : Matrix (Fin 2) (Fin 2) F) :
    A.det = A 0 0 * A 1 1 - A 1 0 * A 0 1 := by
  rw [Matrix.det_fin_two]; ring

example (A : Matrix (Fin 3) (Fin 3) F) :
    A.det =
      A 0 0 * A 1 1 * A 2 2 - A 1 0 * A 0 1 * A 2 2 - A 2 0 * A 1 1 * A 0 2
      - A 0 0 * A 2 1 * A 1 2 + A 2 0 * A 0 1 * A 1 2 + A 1 0 * A 2 1 * A 0 2 := by
  rw [Matrix.det_fin_three]; ring

/-- 9.48 The determinant of an upper-triangular matrix is the product of its diagonal
entries: every permutation other than the identity has {lit}`jₖ > k` for some
{lit}`k`. -/
@[avoiding Matrix.det_of_isUpperTriangular]
theorem det_of_upperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUpperTriangular A) : A.det = ∏ k, A k k := by
  rw [det_eq_sum_perm, Finset.sum_eq_single 1]
  · rw [Perm.sign_one, one_smul]
    rfl
  · intro σ _ hσ
    obtain ⟨k, hk⟩ : ∃ k, k < σ k := by
      by_contra! hle
      refine hσ (Equiv.ext fun k => ?_)
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        by_contra hk
        exact hk (σ.injective (ih _ (lt_of_le_of_ne (hle k) hk)))
    have h0 : ∏ k, A (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (hA _ _ hk)
    rw [h0, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! # Properties of Determinants -/

/-- 9.49 (a) {lit}`det(ST) = (det S)(det T)`, because
{lit}`α(STv₁, …, STvₙ) = (det S)(det T) α(v₁, …, vₙ)`. -/
@[avoiding LinearMap.det_comp]
theorem det_comp [Finite F V] (S T : V →ₗ[F] V) :
    LinearMap.det (S ∘ₗ T) = LinearMap.det S * LinearMap.det T := by
  obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) rfl
  refine eq_det_of_altCompOp_eq_smul rfl _ hα (AlternatingMap.ext fun v => ?_)
  calc α (fun k => S (T (v k))) = LinearMap.det S * α (fun k => T (v k)) :=
        map_op_eq_det_mul rfl S α _
    _ = LinearMap.det S * LinearMap.det T * α v := by rw [map_op_eq_det_mul rfl, mul_assoc]

/-- 9.49 (b) {lit}`det(AB) = (det A)(det B)`, from (a) for the operators on {lit}`Fⁿ`. -/
@[avoiding Matrix.det_mul]
theorem det_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (A * B).det = A.det * B.det := by
  rw [det_eq_det_toLin', det_eq_det_toLin', det_eq_det_toLin', Matrix.toLin'_mul, det_comp]

/-- 9.50 {lit}`T` is invertible iff {lit}`det T ≠ 0`. If {lit}`det T ≠ 0` and
{lit}`v ≠ 0`, extend {lit}`v` to a basis {lit}`v, e₂, …, eₙ`; then
{lit}`α(Tv, Te₂, …, Teₙ) = (det T) α(v, e₂, …, eₙ) ≠ 0`, so {lit}`Tv ≠ 0`. -/
@[avoiding LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.isUnit_iff_isUnit_det]
theorem isInvertible_iff_det_ne_zero [Finite F V] (T : V →ₗ[F] V) :
    IsInvertible T ↔ LinearMap.det T ≠ 0 := by
  constructor
  · rintro ⟨S, hST, -⟩ h0
    have h := det_comp S T
    rw [hST, det_id, h0, mul_zero] at h
    exact one_ne_zero h
  · intro hdet
    rw [LADR.Section_3D.isInvertible_iff_injective rfl, ← LinearMap.ker_eq_bot,
      LinearMap.ker_eq_bot']
    intro v hTv
    by_contra hv
    obtain ⟨n, e, hle, he, hev⟩ := LADR.Section_2B.exists_basis_extending
      (F := F) (fun _ : Fin 1 => v) (LinearIndependent.of_subsingleton 0 hv)
    have hn : n = finrank F V := LADR.Section_2C.isBasis_card_eq_finrank e he
    obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) hn
    refine mul_ne_zero hdet ((map_ne_zero_iff_linearIndependent hn α hα e).mpr he.1) ?_
    rw [← map_op_eq_det_mul hn]
    exact α.map_coord_zero (Fin.castLE hle 0) (by rw [hev, hTv])

/-- 9.50 {lit}`det(T⁻¹) = 1 / det T`. -/
theorem det_inv [Finite F V] {T : V →ₗ[F] V} (h : IsInvertible T) :
    LinearMap.det h.inv = 1 / LinearMap.det T := by
  rw [eq_div_iff ((isInvertible_iff_det_ne_zero T).mp h), ← det_comp, h.inv_comp, det_id]

/-- 9.51 {lit}`λ` is an eigenvalue of {lit}`T` iff {lit}`det(λI − T) = 0`, by 5.7 and
9.50. -/
@[avoiding Module.End.hasEigenvalue_iff_isRoot_charpoly]
theorem hasEigenvalue_iff_det_eq_zero [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    HasEigenvalue T γ ↔ LinearMap.det (γ • LinearMap.id - T) = 0 := by
  have h := (LADR.Section_5A.tfae_isEigenvalue T γ).out 1 4
  rw [h, isInvertible_iff_det_ne_zero, not_not,
    show γ • LinearMap.id - T = (-1 : F) • (T - γ • LinearMap.id) by
      rw [neg_one_smul, neg_sub],
    det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

/-- 9.52 Determinant is a similarity invariant: if {lit}`S : W → V` is an invertible
linear map then {lit}`det(S⁻¹TS) = det T`. For {lit}`τ ∈ W⁽ⁿ⁾_alt` apply 9.41 to
{lit}`α(v₁, …, vₙ) = τ(S⁻¹v₁, …, S⁻¹vₙ)`. -/
@[avoiding LinearMap.det_conj]
theorem det_similar {W : Type*} [AddCommGroup W] [Module F W] [Finite F V] (T : V →ₗ[F] V)
    (S : W ≃ₗ[F] V) :
    LinearMap.det ((S.symm : V →ₗ[F] W) ∘ₗ T ∘ₗ (S : W →ₗ[F] V)) = LinearMap.det T := by
  have : Finite F W := Module.Finite.equiv S.symm
  have hn : finrank F V = finrank F W := S.finrank_eq.symm
  obtain ⟨τ, hτ⟩ := exists_alternating_ne_zero (F := F) (V := W) hn
  refine eq_det_of_altCompOp_eq_smul hn _ hτ (AlternatingMap.ext fun w => ?_)
  have h := map_op_eq_det_mul rfl T (τ.compLinearMap (S.symm : V →ₗ[F] W)) fun k => S (w k)
  simpa using h

/-- 9.53 {lit}`det T = det ℳ(T, (e₁, …, eₙ))` for every basis: with
{lit}`S : Fⁿ → V` taking the standard basis to {lit}`e₁, …, eₙ`, the operator
{lit}`S⁻¹TS` has the same matrix as {lit}`T`. -/
@[avoiding LinearMap.det_toMatrix]
theorem det_eq_det_matrixOf {n : ℕ} {e : Fin n → V} (he : IsBasis F e) (T : V →ₗ[F] V) :
    LinearMap.det T = (matrixOf he he T).det := by
  have : Finite F V := Module.Finite.of_basis he.toModuleBasis
  rw [← det_similar T he.toModuleBasis.equivFun.symm, det_eq_det_toLin']
  congr 1
  refine LinearMap.toMatrix'.injective ?_
  rw [LinearMap.toMatrix'_toLin']
  ext j k
  rw [LinearMap.toMatrix'_apply, matrixOf_apply]
  simp

/-- 9.53 for a {name}`Module.Basis`. -/
theorem det_eq_det_toMatrix {n : ℕ} (e : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    LinearMap.det T = (LinearMap.toMatrix e e T).det := by
  have he : IsBasis F e := ⟨e.linearIndependent, e.span_eq⟩
  have : he.toModuleBasis = e := Module.Basis.eq_of_apply_eq fun k => he.toModuleBasis_apply k
  rw [det_eq_det_matrixOf he, matrixOf, this]

/-- Regrouping a product over the diagonal of an upper-triangular matrix of {lit}`T` by
eigenvalue: each eigenvalue appears as often as its multiplicity (8.31). -/
theorem prod_diag_eq_prod_eigenvalues {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) {n : ℕ} {e : Fin n → V} (he : IsBasis ℂ e)
    (hA : IsUpperTriangular (matrixOf he he T)) (g : ℂ → ℂ) :
    ∏ k, g (matrixOf he he T k k) = ∏ μ ∈ eigenvalues T, g μ ^ LADR.Section_8B.multiplicity T μ := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := eigenvalues T)
    (g := fun k => matrixOf he he T k k) fun k _ => (LADR.Section_8B.mem_eigenvalues T _).mpr
      ((LADR.Section_5C.isEigenvalue_iff_diag he T hA _).mpr ⟨k, rfl⟩)]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [LADR.Section_8B.multiplicity_eq_diagonal_count T he hA μ,
    Finset.prod_congr rfl fun k hk => congrArg g (Finset.mem_filter.mp hk).2, Finset.prod_const]

/-- 9.55 Over {lit}`ℂ`, {lit}`det T` is the product of the eigenvalues of {lit}`T`, each
included as many times as its multiplicity (8.37, 9.53, 9.48). -/
@[avoiding Matrix.det_eq_prod_roots_charpoly]
theorem det_eq_prod_eigenvalues {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : LinearMap.det T = ∏ μ ∈ eigenvalues T, μ ^ LADR.Section_8B.multiplicity T μ := by
  obtain ⟨n, e, he, hA⟩ := LADR.Section_5C.exists_upperTriangular_complex T
  rw [det_eq_det_matrixOf he, det_of_upperTriangular hA]
  exact prod_diag_eq_prod_eigenvalues T he hA id

/-- The alternating form {lit}`v₁, …, vₙ ↦ det((v₁ ⋯ vₙ)ᵗ)` in the proof of 9.56(a).
It is multilinear by 9.46. If {lit}`vⱼ = vₖ` with {lit}`j ≠ k`, then rows {lit}`j` and
{lit}`k` of {lit}`(v₁ ⋯ vₙ)ᵗB` are equal for every {lit}`B`, so the matrix is not
invertible and its determinant is {lit}`0`. -/
def detRows (F : Type*) [Field F] (n : ℕ) : (Fin n → F) [⋀^Fin n]→ₗ[F] F :=
  have key : ∀ v : Fin n → Fin n → F, (∑ σ : Perm (Fin n), Perm.sign σ •
      (MultilinearMap.mkPiAlgebra F (Fin n) F).compLinearMap
        fun j => (LinearMap.proj (σ⁻¹ j) : (Fin n → F) →ₗ[F] F)) v = (Matrix.of v).det := by
    intro v
    rw [det_eq_sum_perm, sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    congr 1
    exact (Fintype.prod_equiv σ _ _ fun k => by simp).symm
  { ∑ σ : Perm (Fin n), Perm.sign σ • (MultilinearMap.mkPiAlgebra F (Fin n) F).compLinearMap
      fun j => (LinearMap.proj (σ⁻¹ j) : (Fin n → F) →ₗ[F] F) with
    map_eq_zero_of_eq' := by
      intro v j k hv hjk
      refine (key v).trans (by_contra fun hdet => ?_)
      have h1 := Matrix.mul_nonsing_inv (Matrix.of v) (isUnit_iff_ne_zero.mpr hdet)
      have hrow : (Matrix.of v * (Matrix.of v)⁻¹) j j = (Matrix.of v * (Matrix.of v)⁻¹) k j := by
        simp only [Matrix.mul_apply, Matrix.of_apply, hv]
      rw [h1, Matrix.one_apply_eq, Matrix.one_apply_ne hjk.symm] at hrow
      exact one_ne_zero hrow }

theorem detRows_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : detRows F n A.row = A.det := by
  show (∑ σ : Perm (Fin n), Perm.sign σ • (MultilinearMap.mkPiAlgebra F (Fin n) F).compLinearMap
      fun j => (LinearMap.proj (σ⁻¹ j) : (Fin n → F) →ₗ[F] F)) A.row = _
  rw [det_eq_sum_perm, sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  congr 1
  exact (Fintype.prod_equiv σ _ _ fun k => by simp).symm

/-- 9.56 (a) {lit}`det Aᵗ = det A`: {name}`detRows` and {name}`detColumns` are
alternating {lit}`n`-linear forms on {lit}`Fⁿ` that are both {lit}`1` on the standard
basis, so they are equal by 9.37. -/
@[avoiding Matrix.det_transpose]
theorem det_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : A.transpose.det = A.det := by
  have hcol := detColumns_stdBasis (F := F) n
  have hrow : detRows F n (fun k => Pi.single k 1) = 1 := by
    have h1 : (fun k => Pi.single k 1) = (1 : Matrix (Fin n) (Fin n) F).row := by
      ext j k
      rw [Matrix.row, Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [h1, detRows_apply, Matrix.det_one]
  obtain ⟨c, hc⟩ := LADR.Section_9B.exists_eq_smul (Module.finrank_fin_fun F).symm
    (detColumns F n) (detRows F n) fun h => by simp [h] at hcol
  have hc1 : c = 1 := by
    have := DFunLike.congr_fun hc fun k => Pi.single k 1
    rw [hrow, smul_apply, hcol, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [← detRows_apply, hc, hc1, one_smul]
  exact detColumns_apply A

/-- 9.56 (b) {lit}`det T' = det T`, by (a), 9.53 and 3.132. -/
@[avoiding LinearMap.det_dualMap]
theorem det_dualMap [Finite F V] (T : V →ₗ[F] V) :
    LinearMap.det T.dualMap = LinearMap.det T := by
  obtain ⟨n, e, he⟩ := LADR.Section_2B.exists_basis (F := F) (V := V)
  rw [det_eq_det_toMatrix he.toModuleBasis.dualBasis,
    LADR.Section_3F.toMatrix_dualMap_eq_transpose e e he he, det_transpose,
    det_eq_det_toMatrix he.toModuleBasis]

section RowsAndColumns

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) F)

/-! 9.57 Helpful results in evaluating determinants. The column statements follow from
9.45, and the row statements from those by 9.56(a). -/

/-- 9.57 (a) If two columns are equal then the determinant is {lit}`0`. -/
@[avoiding Matrix.det_zero_of_column_eq]
theorem det_eq_zero_of_col_eq {j k : Fin n} (hjk : j ≠ k) (h : A.col j = A.col k) :
    A.det = 0 := by
  rw [← detColumns_apply]
  exact (detColumns F n).map_eq_zero_of_eq _ h hjk

/-- 9.57 (a) If two rows are equal then the determinant is {lit}`0`. -/
@[avoiding Matrix.det_zero_of_row_eq]
theorem det_eq_zero_of_row_eq {j k : Fin n} (hjk : j ≠ k) (h : A.row j = A.row k) :
    A.det = 0 := by
  rw [← det_transpose]
  exact det_eq_zero_of_col_eq A.transpose hjk h

/-- 9.57 (b) Swapping two columns changes the sign of the determinant. -/
@[avoiding Matrix.det_permute']
theorem det_swap_cols {j k : Fin n} (hjk : j ≠ k) :
    A.det = -(A.submatrix id (swap j k)).det := by
  rw [← detColumns_apply, ← detColumns_apply, eq_neg_iff_add_eq_zero, add_comm,
    ← eq_neg_iff_add_eq_zero]
  exact LADR.Section_9B.map_comp_swap (detColumns F n) A.col hjk

/-- 9.57 (b) Swapping two rows changes the sign of the determinant. -/
@[avoiding Matrix.det_permute]
theorem det_swap_rows {j k : Fin n} (hjk : j ≠ k) :
    A.det = -(A.submatrix (swap j k) id).det := by
  rw [← det_transpose A, ← det_transpose (A.submatrix _ _)]
  exact det_swap_cols A.transpose hjk

omit [Field F] in
/-- The matrix with column {lit}`k` replaced, read as a list of columns. -/
theorem col_updateCol (k : Fin n) (w : Fin n → F) :
    (A.updateCol k w).col = Function.update A.col k w := by
  funext i j
  show A.updateCol k w j i = _
  rw [Matrix.updateCol_apply, Function.update_apply]
  split_ifs <;> rfl

/-- 9.57 (c) Multiplying one column by a scalar multiplies the determinant by it. -/
@[avoiding Matrix.det_updateCol_smul]
theorem det_smul_col (k : Fin n) (c : F) :
    (A.updateCol k (c • A.col k)).det = c * A.det := by
  rw [← detColumns_apply, col_updateCol, AlternatingMap.map_update_smul,
    Function.update_eq_self, detColumns_apply, smul_eq_mul]

/-- 9.57 (c) Multiplying one row by a scalar multiplies the determinant by it. -/
@[avoiding Matrix.det_updateRow_smul]
theorem det_smul_row (k : Fin n) (c : F) :
    (A.updateRow k (c • A.row k)).det = c * A.det := by
  rw [← det_transpose, ← Matrix.updateCol_transpose, ← det_transpose A]
  exact det_smul_col A.transpose k c

/-- 9.57 (d) Adding a scalar multiple of one column to another does not change the
determinant. -/
@[avoiding Matrix.det_updateCol_add_smul_self]
theorem det_add_smul_col {j k : Fin n} (hjk : j ≠ k) (c : F) :
    (A.updateCol j (A.col j + c • A.col k)).det = A.det := by
  rw [← detColumns_apply, col_updateCol, AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, Function.update_eq_self, detColumns_apply,
    (detColumns F n).map_eq_zero_of_eq _ _ hjk, smul_zero, add_zero]
  rw [Function.update_self, Function.update_of_ne hjk.symm]

/-- 9.57 (e) Adding a scalar multiple of one row to another does not change the
determinant. -/
@[avoiding Matrix.det_updateRow_add_smul_self]
theorem det_add_smul_row {j k : Fin n} (hjk : j ≠ k) (c : F) :
    (A.updateRow j (A.row j + c • A.row k)).det = A.det := by
  rw [← det_transpose, ← Matrix.updateCol_transpose, ← det_transpose A]
  exact det_add_smul_col A.transpose hjk c

end RowsAndColumns

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- 9.56 (c) {lit}`det(T*)` is the complex conjugate of {lit}`det T`: in an orthonormal
basis the matrix of {lit}`T*` is the conjugate transpose of the matrix of {lit}`T`
(7.9); use 9.53, 9.46 and (a). -/
@[avoiding LinearMap.det_adjoint, Matrix.det_conjTranspose]
theorem det_adjoint (T : E →ₗ[𝕜] E) : LinearMap.det T∗ = conj (LinearMap.det T) := by
  set e := stdOrthonormalBasis 𝕜 E
  rw [det_eq_det_toMatrix e.toBasis, det_eq_det_toMatrix e.toBasis T,
    LADR.Section_7A.toMatrix_adjoint_eq_conjTranspose e e, ← det_transpose, det_eq_sum_perm,
    det_eq_sum_perm, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  rfl

/-- 9.58 Every unitary operator has determinant with absolute value {lit}`1`:
{lit}`1 = det(S*S) = |det S|²`. -/
theorem norm_det_of_mem_unitary {S : E →ₗ[𝕜] E} (hS : S ∈ unitary (E →ₗ[𝕜] E)) :
    ‖LinearMap.det S‖ = 1 := by
  have h : ((‖LinearMap.det S‖ : 𝕜)) ^ 2 = 1 := by
    rw [← RCLike.conj_mul, ← det_adjoint, ← det_comp,
      ((LADR.Section_7D.mem_unitary_iff_adjoint S).mp hS).1]
    exact det_id
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

open scoped ComplexOrder in
/-- 9.59 Every positive operator has nonnegative determinant: by the spectral theorem
and 9.42 it is a product of eigenvalues of {lit}`T`, which are nonnegative (7.38). -/
theorem det_nonneg_of_isPositive {T : E →ₗ[𝕜] E} (hT : T.IsPositive) :
    0 ≤ LinearMap.det T := by
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  rw [det_eq_prod_of_apply_eq_smul e.toBasis T (fun k => (μ k : 𝕜)) fun k => by
    rw [OrthonormalBasis.coe_toBasis, he]]
  refine Finset.prod_nonneg fun k _ => LADR.Section_7C.eigenvalue_nonneg hT ?_
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (he k), e.orthonormal.ne_zero k⟩

/-- 9.60 {lit}`|det T| = √det(T*T)`, since {lit}`|det T|² = det(T*T)` by 9.56(c) and
9.49(a). -/
theorem norm_det_eq_sqrt (T : E →ₗ[𝕜] E) :
    ‖LinearMap.det T‖ = √(RCLike.re (LinearMap.det (T∗ ∘ₗ T))) := by
  rw [det_comp, det_adjoint, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]

/-- 9.60 {lit}`|det T|` is the product of the singular values of {lit}`T`: on an
orthonormal basis of eigenvectors, {lit}`T*T` has eigenvalues {lit}`s₁², …, sₙ²`, so
{lit}`det(T*T) = s₁² ⋯ sₙ²` by 9.42. -/
theorem norm_det_eq_prod_singularValues (T : E →ₗ[𝕜] E) :
    ‖LinearMap.det T‖ = ∏ k, LADR.Section_7E.singularValues T k := by
  rw [norm_det_eq_sqrt, det_eq_prod_of_apply_eq_smul (LADR.Section_7E.svdBasis T).toBasis _
      (fun k => ((LADR.Section_7E.singularValues T k ^ 2 : ℝ) : 𝕜)) fun k => ?_,
    ← RCLike.ofReal_prod, RCLike.ofReal_re, Finset.prod_pow,
    Real.sqrt_sq (Finset.prod_nonneg fun k _ => LADR.Section_7E.singularValues_nonneg T k)]
  rw [OrthonormalBasis.coe_toBasis]
  exact LADR.Section_7E.adjComp_apply_svdBasis T k

end InnerProduct

/-- 9.61 {lit}`volume T(Ω) = |det T| (volume Ω)` for {lit}`T ∈ ℒ(ℝⁿ)` and
{lit}`Ω ⊆ ℝⁿ`. Volume is Lebesgue measure, so this is mathlib's change-of-variables
theorem rather than a consequence of Axler's informal 7.111. -/
theorem volume_image {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.volume (T '' Ω) =
      ENNReal.ofReal |LinearMap.det T| * MeasureTheory.volume Ω :=
  MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume T Ω

/-- 7.111 {lit}`volume T(Ω) = (s₁ ⋯ sₙ)(volume Ω)`, where {lit}`s₁, …, sₙ` are the
singular values of {lit}`T` (9.61 and 9.60). -/
theorem volume_image_eq_prod_singularValues {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.volume (T '' Ω) =
      ENNReal.ofReal (∏ k, LADR.Section_7E.singularValues T k) * MeasureTheory.volume Ω := by
  rw [volume_image, ← Real.norm_eq_abs, norm_det_eq_prod_singularValues]

/-- 9.62 Over {lit}`ℂ`, {lit}`det(zI − T) = (z − λ₁)^{d₁} ⋯ (z − λₘ)^{dₘ}`, the
characteristic polynomial of 8.26 at {lit}`z`: in the basis of 8.37, {lit}`zI − T` is
upper triangular with {lit}`z − λₖ` appearing {lit}`dₖ` times on the diagonal. -/
theorem det_smul_id_sub_eq_eval {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) (z : ℂ) :
    LinearMap.det (z • LinearMap.id - T) = (LADR.Section_8B.charpoly T).eval z := by
  obtain ⟨n, e, he, hA⟩ := LADR.Section_5C.exists_upperTriangular_complex T
  have hM : matrixOf he he (z • LinearMap.id - T) = z • 1 - matrixOf he he T := by
    rw [← LADR.Section_3D.matrixOf_id_self he]
    simp only [matrixOf, map_sub, map_smul]
  have hup : IsUpperTriangular (matrixOf he he (z • LinearMap.id - T)) := fun j k hkj => by
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hkj.ne', hA j k hkj,
      smul_zero, sub_zero]
  rw [det_eq_det_matrixOf he, det_of_upperTriangular hup, LADR.Section_8B.charpoly,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← prod_diag_eq_prod_eigenvalues T he hA fun μ => z - μ]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- 9.63 Definition: the characteristic polynomial of {lit}`T` is the polynomial
{lit}`z ↦ det(zI − T)`; mathlib's {name}`LinearMap.charpoly`. -/
theorem eval_charpoly [Finite F V] (T : V →ₗ[F] V) (z : F) :
    (LinearMap.charpoly T).eval z = LinearMap.det (z • LinearMap.id - T) := by
  rw [LinearMap.eval_charpoly, ← Module.algebraMap_end_eq_smul_id]

/-- Over {lit}`ℂ` the definitions 9.63 and 8.26 agree, by 9.62. -/
theorem charpoly_eq_charpoly_8B {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : LinearMap.charpoly T = LADR.Section_8B.charpoly T :=
  Polynomial.funext fun z => by rw [eval_charpoly, det_smul_id_sub_eq_eval]

/-- The characteristic polynomial is a monic polynomial of degree {lit}`dim V`. -/
example [Finite F V] (T : V →ₗ[F] V) :
    (LinearMap.charpoly T).Monic ∧ (LinearMap.charpoly T).natDegree = finrank F V :=
  ⟨LinearMap.charpoly_monic T, LinearMap.charpoly_natDegree T⟩

/-- The zeros in {lit}`F` of the characteristic polynomial are the eigenvalues of
{lit}`T` (9.51). -/
theorem isRoot_charpoly_iff_hasEigenvalue [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    (LinearMap.charpoly T).IsRoot γ ↔ HasEigenvalue T γ := by
  rw [Polynomial.IsRoot.def, eval_charpoly, hasEigenvalue_iff_det_eq_zero]

/-- 9.64 Cayley–Hamilton theorem: if {lit}`q` is the characteristic polynomial of
{lit}`T` then {lit}`q(T) = 0`. The hypothesis {lit}`[Algebra F ℂ]` covers Axler's
{lit}`F = ℝ` and {lit}`F = ℂ`. If {lit}`A` is a matrix of {lit}`T`, the operator
{lit}`S` on {lit}`ℂⁿ` with matrix {lit}`A` has characteristic polynomial {lit}`q` too, so
{lit}`0 = q(S) = q(A) = q(T)` by 8.29. -/
@[avoiding LinearMap.aeval_self_charpoly, Matrix.aeval_self_charpoly]
theorem cayley_hamilton [Algebra F ℂ] [Finite F V] (T : V →ₗ[F] V) :
    Polynomial.aeval T (LinearMap.charpoly T) = 0 := by
  let e := Module.finBasis F V
  set A := LinearMap.toMatrix e e T with hA
  set A' : Matrix (Fin (finrank F V)) (Fin (finrank F V)) ℂ := A.map (algebraMap F ℂ) with hA'
  set S := Matrix.toLinAlgEquiv' A' with hS
  have hqS : LinearMap.charpoly S = (LinearMap.charpoly T).map (algebraMap F ℂ) := by
    rw [← LinearMap.charpoly_toMatrix T e, ← hA, ← Matrix.charpoly_map]
    exact Matrix.charpoly_toLin' A'
  have h0 : Polynomial.aeval S (LinearMap.charpoly S) = 0 := by
    rw [charpoly_eq_charpoly_8B]
    exact LADR.Section_8B.aeval_self_charpoly S
  -- {lit}`q(A) = 0` as a complex matrix, hence as a matrix over {lit}`F`
  have h1 : Polynomial.aeval A (LinearMap.charpoly T) = 0 := by
    rw [hqS, hS, Polynomial.aeval_algHom_apply, map_eq_zero_iff _ (AlgEquiv.injective _),
      Polynomial.aeval_map_algebraMap] at h0
    refine Matrix.map_injective (algebraMap F ℂ).injective ?_
    have h := Polynomial.aeval_algHom_apply (Algebra.ofId F ℂ).mapMatrix A (LinearMap.charpoly T)
    exact h.symm.trans (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  refine (LinearMap.toMatrixAlgEquiv e).injective ?_
  rw [← Polynomial.aeval_algHom_apply, map_zero]
  exact h1

/-! 9.65 Characteristic polynomial, trace, and determinant: with {lit}`n = dim V` the
characteristic polynomial is {lit}`zⁿ − (tr T)zⁿ⁻¹ + ⋯ + (−1)ⁿ(det T)`. That it is monic
of degree {lit}`n` was noted after 9.63. -/

/-- 9.65 The constant term is {lit}`(−1)ⁿ det T`, being the value {lit}`det(−T)` at
{lit}`z = 0`. -/
@[avoiding LinearMap.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff]
theorem charpoly_coeff_zero [Finite F V] (T : V →ₗ[F] V) :
    (LinearMap.charpoly T).coeff 0 = (-1) ^ finrank F V * LinearMap.det T := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpoly, ← det_smul]
  congr 1
  rw [zero_smul, zero_sub, neg_one_smul]

/-- 9.65 The coefficient of {lit}`zⁿ⁻¹` is {lit}`−tr T`. In the formula 9.46 for
{lit}`det(zI − A)` the identity permutation contributes
{lit}`(z − A₁,₁) ⋯ (z − Aₙ,ₙ)`, and the other permutations contribute terms of degree
at most {lit}`n − 2` ({name}`Matrix.charpoly_sub_diagonal_degree_lt`). -/
@[avoiding LinearMap.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff]
theorem charpoly_coeff_pred [Finite F V] [Nontrivial V] (T : V →ₗ[F] V) :
    (LinearMap.charpoly T).coeff (finrank F V - 1) = -LinearMap.trace F V T := by
  let e := Module.finBasis F V
  set A := LinearMap.toMatrix e e T with hA
  have hlow := Polynomial.coeff_eq_zero_of_degree_lt (Matrix.charpoly_sub_diagonal_degree_lt A)
  have hprod := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ (fun k => A k k)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact Module.finrank_pos)
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  rw [Fintype.card_fin, Polynomial.coeff_sub, hprod, sub_eq_zero] at hlow
  rw [← LinearMap.charpoly_toMatrix T e, ← hA, hlow, LinearMap.trace_eq_matrix_trace F e]
  rfl

open scoped Matrix in
/-- 9.66 Hadamard's inequality: if {lit}`v₁, …, vₙ` are the columns of {lit}`A`, then
{lit}`|det A| ≤ ‖v₁‖ ⋯ ‖vₙ‖`. If {lit}`A = QR` is the QR factorization (7.58), then
{lit}`|det A| = |det R| = ∏ Rₖ,ₖ ≤ ∏ ‖R_{·,k}‖ = ∏ ‖QR_{·,k}‖ = ∏ ‖vₖ‖`. -/
theorem hadamard_inequality {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.det‖ ≤ ∏ k, ‖(WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin n))‖ := by
  by_cases hA : LinearIndependent 𝕜 A.col
  · obtain ⟨Q, R, hQ, hR, -, hQR⟩ := LADR.Section_7D.QR_factorization A hA
    have hQ' := (LADR.Section_7D.mem_unitaryGroup_iff_toEuclideanLin Q).mp hQ
    have hdetQ : ‖Q.det‖ = 1 := by
      rw [← norm_det_of_mem_unitary hQ', det_eq_det_toMatrix
        (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis, LADR.Section_7D.toMatrix_toEuclideanLin]
    have hcol : ∀ k, (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin n)) =
        Matrix.toEuclideanLin Q (WithLp.toLp 2 (R.col k)) := fun k => by
      rw [hQR]
      ext j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hQR, det_mul, norm_mul, hdetQ, one_mul, det_of_upperTriangular fun j k h => hR h,
      norm_prod, ← hQR]
    refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
    rw [hcol, LADR.Section_7D.isometry_norm_map
      ((LADR.Section_7D.mem_unitary_iff_isometry _).mp hQ')]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (R.col k) : EuclideanSpace 𝕜 (Fin n)) k
  · rw [Matrix.det_eq_zero_of_not_linearIndependent_cols hA, norm_zero]
    exact Finset.prod_nonneg fun k _ => norm_nonneg _

/-- 9.67 Determinant of the Vandermonde matrix:
{lit}`det A = ∏_{j < k} (βₖ − βⱼ)`, where row {lit}`j` of {lit}`A` is
{lit}`1, βⱼ, βⱼ², …, βⱼⁿ⁻¹`. Let column {lit}`k` of {lit}`B` hold the coefficients of
{lit}`(z − β₁) ⋯ (z − βₖ₋₁)`. Then {lit}`B` is upper triangular with {lit}`1`s on the
diagonal, and {lit}`C = AB` is lower triangular, with
{lit}`Cⱼ,ₖ = (βⱼ − β₁) ⋯ (βⱼ − βₖ₋₁)`. -/
@[avoiding Matrix.det_vandermonde]
theorem det_vandermonde {n : ℕ} (β : Fin n → F) :
    (Matrix.vandermonde β).det = ∏ k : Fin n, ∏ j ∈ Finset.Iio k, (β k - β j) := by
  set p : Fin n → Polynomial F := fun k => ∏ i ∈ Finset.Iio k, (X - C (β i)) with hp
  have hmonic : ∀ k, (p k).Monic := fun k =>
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : ∀ k, (p k).natDegree = k := fun k => by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  set B : Matrix (Fin n) (Fin n) F := Matrix.of fun j k => (p k).coeff j with hB
  have hBtri : IsUpperTriangular B := fun j k hkj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hkj)
  have hdetB : B.det = 1 := by
    rw [det_of_upperTriangular hBtri]
    refine Finset.prod_eq_one fun k _ => ?_
    have := (hmonic k).coeff_natDegree
    rwa [hdeg] at this
  have hC : Matrix.vandermonde β * B = Matrix.of fun j k => ∏ i ∈ Finset.Iio k, (β j - β i) := by
    ext j k
    rw [Matrix.mul_apply, Matrix.of_apply]
    have : (p k).eval (β j) = ∏ i ∈ Finset.Iio k, (β j - β i) := by
      simp [hp, Polynomial.eval_prod]
    rw [← this, Polynomial.eval_eq_sum_range' (n := n) (by rw [hdeg]; exact k.2),
      ← Fin.sum_univ_eq_sum_range (fun i => (p k).coeff i * β j ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← mul_one (Matrix.det _), ← hdetB, ← det_mul, hC, ← det_transpose,
    det_of_upperTriangular fun j k hkj => ?_]
  · rfl
  · exact Finset.prod_eq_zero (Finset.mem_Iio.mpr hkj) (sub_self _)

/-! # Exercises 9C -/

/-- 9C.1 Prove or give a counterexample: if {lit}`S, T ∈ ℒ(V)`, then
{lit}`det(S + T) = det S + det T`. -/
def exercise_9C_1 (K : Type u) [Field K] :
    Decidable (∀ (E : Type u) [AddCommGroup E] [Module K E] [Finite K E] (S T : E →ₗ[K] E),
      LinearMap.det (S + T) = LinearMap.det S + LinearMap.det T) := by
  sorry

/-- 9C.2 If the first column of a square matrix {lit}`A` is zero except possibly for
{lit}`A₁,₁`, and {lit}`B` is {lit}`A` with the first row and first column deleted, then
{lit}`det A = A₁,₁ det B`. -/
@[avoiding Matrix.det_succ_column_zero, Matrix.det_succ_column]
theorem exercise_9C_2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (h : ∀ j : Fin (n + 1), j ≠ 0 → A j 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  sorry

/-- 9C.3 If {lit}`T` is nilpotent then {lit}`det(I + T) = 1`. -/
theorem exercise_9C_3 [Finite F V] (T : V →ₗ[F] V) (h : IsNilpotent T) :
    LinearMap.det (LinearMap.id + T) = 1 := by
  sorry

/-- 9C.4 {lit}`S` is unitary iff {lit}`|det S| = ‖S‖ = 1`. ({lit}`V ≠ {0}`, since
{lit}`‖I‖ = 0` on {lit}`{0}`.) -/
theorem exercise_9C_4 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E] (S : E →ₗ[𝕜] E) :
    S ∈ unitary (E →ₗ[𝕜] E) ↔
      ‖LinearMap.det S‖ = 1 ∧ LADR.Section_7F.opNorm S = 1 := by
  sorry

/-- 9C.5 If {lit}`A` is block upper triangular with square blocks {lit}`A₁, …, Aₘ` on
the diagonal, then {lit}`det A = (det A₁) ⋯ (det Aₘ)`. An index {lit}`⟨i, j⟩` is position
{lit}`j` of block {lit}`i`. -/
@[avoiding Matrix.BlockTriangular.det, Matrix.BlockTriangular.det_fintype,
  Matrix.det_fromBlocks_zero₂₁]
theorem exercise_9C_5 {m : ℕ} {d : Fin m → ℕ}
    (A : Matrix (Σ i : Fin m, Fin (d i)) (Σ i : Fin m, Fin (d i)) F)
    (hA : ∀ p q, q.1 < p.1 → A p q = 0) :
    A.det = ∏ i, (A.submatrix (Sigma.mk i) (Sigma.mk i)).det := by
  sorry

/-- 9C.6 Permuting the columns of {lit}`A` by {lit}`(m₁, …, mₙ) ∈ perm n` multiplies its
determinant by {lit}`sign(m₁, …, mₙ)`. -/
@[avoiding Matrix.det_permute']
theorem exercise_9C_6 {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (σ : Perm (Fin n)) :
    (A.submatrix id σ).det = Perm.sign σ • A.det := by
  sorry

/-- 9C.7 If {lit}`T` is invertible, {lit}`p` is its characteristic polynomial and
{lit}`q` is that of {lit}`T⁻¹`, then {lit}`q(z) = (1/p(0)) z^{dim V} p(1/z)` for all
nonzero {lit}`z`. -/
theorem exercise_9C_7 [Finite F V] (T : V →ₗ[F] V) (hT : IsInvertible T) (z : F)
    (hz : z ≠ 0) :
    (LinearMap.charpoly hT.inv).eval z =
      1 / (LinearMap.charpoly T).eval 0 * z ^ finrank F V *
        (LinearMap.charpoly T).eval (1 / z) := by
  sorry

/-- 9C.8 If an operator {lit}`T` on a real vector space has no eigenvalues then
{lit}`det T > 0`. -/
theorem exercise_9C_8 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) (h : ∀ γ : ℝ, ¬ HasEigenvalue T γ) :
    0 < LinearMap.det T := by
  sorry

/-- 9C.9 If {lit}`V` is a real vector space of even dimension and {lit}`det T < 0`, then
{lit}`T` has at least two distinct eigenvalues. -/
theorem exercise_9C_9 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (hdim : Even (finrank ℝ V)) (T : V →ₗ[ℝ] V) (h : LinearMap.det T < 0) :
    ∃ a b : ℝ, a ≠ b ∧ HasEigenvalue T a ∧ HasEigenvalue T b := by
  sorry

/-- 9C.10 Without using the minimal polynomial: an operator on a real vector space of
odd dimension has an eigenvalue (previously 5.34). -/
@[avoiding LADR.Section_5B.exists_eigenvalue_of_odd_finrank, minpoly]
theorem exercise_9C_10 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (hdim : Odd (finrank ℝ V)) (T : V →ₗ[ℝ] V) :
    ∃ γ : ℝ, HasEigenvalue T γ := by
  sorry

/-- 9C.11 Prove or give a counterexample: if {lit}`𝐅 = ℝ`, {lit}`T ∈ ℒ(V)` and
{lit}`det T > 0`, then {lit}`T` has a square root. -/
def exercise_9C_11 :
    Decidable (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [Finite ℝ E] (T : E →ₗ[ℝ] E),
      0 < LinearMap.det T → ∃ R : E →ₗ[ℝ] E, LADR.Section_7C.IsSquareRoot R T) := by
  sorry

/-- 9C.12 If {lit}`S` is invertible, then {lit}`p(z) = det(zS − T)` is a polynomial of
degree {lit}`dim V` whose coefficient of {lit}`z^{dim V}` is {lit}`det S`. -/
theorem exercise_9C_12 [Finite F V] (S T : V →ₗ[F] V) (hS : IsInvertible S) :
    ∃ p : Polynomial F, p.natDegree = finrank F V ∧
      p.coeff (finrank F V) = LinearMap.det S ∧
      ∀ z : F, p.eval z = LinearMap.det (z • S - T) := by
  sorry

/-- 9C.13 (a): the formula, in terms of the eigenvalues {lit}`λ₁, …, λₙ`, to be found. -/
noncomputable def coeff_9C_13a {n : ℕ} (γ : Fin n → ℂ) : ℂ := sorry

/-- 9C.13 (b): the formula, in terms of the eigenvalues {lit}`λ₁, …, λₙ`, to be found. -/
noncomputable def coeff_9C_13b {n : ℕ} (γ : Fin n → ℂ) : ℂ := sorry

/-- 9C.13 (a) Over {lit}`ℂ` with {lit}`n = dim V > 2`, let {lit}`λ₁, …, λₙ` be the
eigenvalues of {lit}`T`, each included as many times as its multiplicity. Then the
coefficient of {lit}`zⁿ⁻²` in the characteristic polynomial is {name}`coeff_9C_13a`. -/
theorem exercise_9C_13a {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) {n : ℕ} (hn : n = finrank ℂ V) (h2 : 2 < n) (γ : Fin n → ℂ)
    (hγ : ∀ μ, LADR.Section_8B.multiplicity T μ = (Finset.univ.filter fun k => γ k = μ).card) :
    (LinearMap.charpoly T).coeff (n - 2) = coeff_9C_13a γ := by
  sorry

/-- 9C.13 (b) The coefficient of {lit}`z` is {name}`coeff_9C_13b`. -/
theorem exercise_9C_13b {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) {n : ℕ} (hn : n = finrank ℂ V) (h2 : 2 < n) (γ : Fin n → ℂ)
    (hγ : ∀ μ, LADR.Section_8B.multiplicity T μ = (Finset.univ.filter fun k => γ k = μ).card) :
    (LinearMap.charpoly T).coeff 1 = coeff_9C_13b γ := by
  sorry

/-- 9C.14 If {lit}`T` is positive then {lit}`det √T = √(det T)`. -/
theorem exercise_9C_14 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    (hT : T.IsPositive) :
    LinearMap.det (LADR.Section_7C.sqrt T) =
      ((√(RCLike.re (LinearMap.det T)) : ℝ) : 𝕜) := by
  sorry

/-- 9C.15 Use the polar decomposition (7.93) to give another proof that
{lit}`|det T| = √det(T*T)`. -/
@[avoiding norm_det_eq_sqrt, norm_det_eq_prod_singularValues]
theorem exercise_9C_15 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E) :
    ‖LinearMap.det T‖ = √(RCLike.re (LinearMap.det (T∗ ∘ₗ T))) := by
  sorry

/-- 9C.16 If {lit}`g(x) = det(I + xT)` then {lit}`g′(0) = tr T`. -/
theorem exercise_9C_16 {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [Finite 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    HasDerivAt (fun x : 𝕜 => LinearMap.det (LinearMap.id + x • T))
      (LinearMap.trace 𝕜 V T) 0 := by
  sorry

/-- 9C.17: the volume of the ellipsoid, to be found. -/
noncomputable def volume_9C_17 (a b c : ℝ) : ℝ := sorry

/-- 9C.17 The volume of the ellipsoid
{lit}`{(x, y, z) ∈ ℝ³ : x²/a² + y²/b² + z²/c² < 1}`: find a set {lit}`Ω` of known volume
and an operator {lit}`T` with {lit}`T(Ω)` equal to the ellipsoid, and use 9.61. -/
theorem exercise_9C_17 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 + p 2 ^ 2 / c ^ 2 < 1} =
      ENNReal.ofReal (volume_9C_17 a b c) := by
  sorry

/-- 9C.18 For an invertible {lit}`A`, Hadamard's inequality 9.66 is an equality iff each
column of {lit}`A` is orthogonal to the other columns. -/
theorem exercise_9C_18 {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : IsUnit A) :
    ‖A.det‖ = ∏ k, ‖(WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin n))‖ ↔
      ∀ j k, j ≠ k →
        ⟪(WithLp.toLp 2 (A.col j) : EuclideanSpace 𝕜 (Fin n)),
          (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin n))⟫_𝕜 = 0 := by
  sorry

open scoped ComplexOrder in
/-- 9C.19 (a) If {lit}`T` is positive and {lit}`e₁, …, eₙ` is an orthonormal basis, then
{lit}`det T ≤ ⟨Te₁, e₁⟩ ⋯ ⟨Teₙ, eₙ⟩`. -/
theorem exercise_9C_19a {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (T : E →ₗ[𝕜] E) (hT : T.IsPositive) :
    LinearMap.det T ≤ ∏ k, ⟪e k, T (e k)⟫_𝕜 := by
  sorry

/-- 9C.19 (b) If {lit}`T` is also invertible, then (a) is an equality iff each
{lit}`eₖ` is an eigenvector of {lit}`T`. -/
theorem exercise_9C_19b {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (T : E →ₗ[𝕜] E) (hT : T.IsPositive)
    (hTinv : IsInvertible T) :
    LinearMap.det T = ∏ k, ⟪e k, T (e k)⟫_𝕜 ↔ ∀ k, ∃ μ : 𝕜, HasEigenvector T μ (e k) := by
  sorry

/-- 9C.20 If {lit}`|Aⱼ,ₖ| ≤ c` for all {lit}`j, k` then
{lit}`|det A| ≤ cⁿ n^{n/2}`. -/
theorem exercise_9C_20 {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (c : ℝ) (hc : ∀ j k, ‖A j k‖ ≤ c) :
    ‖A.det‖ ≤ c ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
  sorry

/-- 9C.21 If {lit}`δ : ℂⁿ,ⁿ → ℂ` satisfies {lit}`δ(AB) = δ(A) δ(B)` for all
{lit}`A, B`, and {lit}`δ(A)` is the product of the diagonal entries of {lit}`A` for each
diagonal matrix {lit}`A`, then {lit}`δ = det`. -/
theorem exercise_9C_21 {n : ℕ} (δ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hmul : ∀ A B, δ (A * B) = δ A * δ B)
    (hdiag : ∀ d : Fin n → ℂ, δ (Matrix.diagonal d) = ∏ k, d k) :
    ∀ A, δ A = A.det := by
  sorry

end LADR.Section_9C
