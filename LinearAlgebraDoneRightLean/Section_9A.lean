module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_2B
public import LinearAlgebraDoneRightLean.Section_2C
public import LinearAlgebraDoneRightLean.Section_7A
public import LinearAlgebraDoneRightLean.Section_7B
public import LinearAlgebraDoneRightLean.Section_8D
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 9A: Bilinear Forms and Quadratic Forms

Axler's field {lit}`𝐅` is {lit}`ℝ` or {lit}`ℂ`. Here {lit}`F` is any field; the
results that divide by {lit}`2` assume {lit}`[NeZero (2 : F)]`.
-/

@[expose] public section

namespace LADR.Section_9A

open Module (finrank Dual Basis)
open LinearMap (BilinForm)
open scoped RealInnerProductSpace Matrix LADR

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Bilinear Forms -/

/-! 9.1 Definition: bilinear form, a function {lit}`β : V × V → F` that is linear
in each slot. In mathlib this is {name}`LinearMap.BilinForm`, the curried form
{lit}`V →ₗ[F] V →ₗ[F] F`; {lit}`β(u, v)` is written {lit}`β u v`. -/

example : BilinForm F V = (V →ₗ[F] V →ₗ[F] F) := rfl

/-- Linearity in the first slot: {lit}`v ↦ β(v, u)`. -/
example (β : BilinForm F V) (u v w : V) (a : F) :
    β (v + w) u = β v u + β w u ∧ β (a • v) u = a * β v u :=
  ⟨LinearMap.map_add₂ β v w u, LinearMap.map_smul₂ β a v u⟩

/-- Linearity in the second slot: {lit}`v ↦ β(u, v)`. -/
example (β : BilinForm F V) (u v w : V) (a : F) :
    β u (v + w) = β u v + β u w ∧ β u (a • v) = a * β u v :=
  ⟨map_add (β u) v w, map_smul (β u) a v⟩

/-! 9.2 Example: bilinear forms. -/

/-- 9.2, second bullet: the bilinear form {lit}`β_A` on {lit}`Fⁿ` of an
{lit}`n`-by-{lit}`n` matrix {lit}`A` is mathlib's {name}`Matrix.toBilin'`. -/
theorem toBilin'_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    Matrix.toBilin' A x y = ∑ j, ∑ k, A j k * x j * y k := by
  rw [Matrix.toBilin'_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- 9.2, first bullet: the form with matrix {lit}`A` displayed in the book. -/
def bilin_9_2_a (F : Type*) [Field F] : BilinForm F (Fin 3 → F) :=
  Matrix.toBilin' !![0, 1, 0; 0, 0, -5; 2, 0, 0]

theorem bilin_9_2_a_apply (x y : Fin 3 → F) :
    bilin_9_2_a F x y = x 0 * y 1 - 5 * x 1 * y 2 + 2 * x 2 * y 0 := by
  rw [bilin_9_2_a, toBilin'_apply]
  simp [Fin.sum_univ_three]
  ring

/-- 9.2, fifth bullet: {lit}`β(u, v) = φ(u)τ(v)` for {lit}`φ, τ ∈ V'`. -/
def bilinOfDualPair (φ τ : Dual F V) : BilinForm F V :=
  (LinearMap.mul F F).compl₁₂ φ τ

@[simp] theorem bilinOfDualPair_apply (φ τ : Dual F V) (u v : V) :
    bilinOfDualPair φ τ u v = φ u * τ v := rfl

/-- 9.2, sixth bullet: {lit}`β(u, v) = φ₁(u)τ₁(v) + ⋯ + φₙ(u)τₙ(v)`. -/
def bilinOfDualPairs {n : ℕ} (φ τ : Fin n → Dual F V) : BilinForm F V :=
  ∑ i, bilinOfDualPair (φ i) (τ i)

@[simp] theorem bilinOfDualPairs_apply {n : ℕ} (φ τ : Fin n → Dual F V) (u v : V) :
    bilinOfDualPairs φ τ u v = ∑ i, φ i u * τ i v := by
  simp [bilinOfDualPairs, LinearMap.sum_apply]

/-- 9.2, fourth bullet: {lit}`β(p, q) = p(2) · q′(3)` on {lit}`𝒫ₙ(ℝ)`. -/
noncomputable def bilin_9_2_d (n : ℕ) : BilinForm ℝ (Polynomial.degreeLT ℝ (n + 1)) :=
  bilinOfDualPair
    (Polynomial.leval 2 ∘ₗ (Polynomial.degreeLT ℝ (n + 1)).subtype)
    (Polynomial.leval 3 ∘ₗ Polynomial.derivative ∘ₗ (Polynomial.degreeLT ℝ (n + 1)).subtype)

theorem bilin_9_2_d_apply {n : ℕ} (p q : Polynomial.degreeLT ℝ (n + 1)) :
    bilin_9_2_d n p q =
      (p : Polynomial ℝ).eval 2 * (Polynomial.derivative (q : Polynomial ℝ)).eval 3 := rfl

section RealInner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- 9.2, third bullet: {lit}`β(u, v) = ⟨u, Tv⟩` on a real inner product space. -/
noncomputable def bilinOfOp (T : W →ₗ[ℝ] W) : BilinForm ℝ W :=
  BilinForm.compRight (innerₗ W) T

@[simp] theorem bilinOfOp_apply (T : W →ₗ[ℝ] W) (u v : W) : bilinOfOp T u v = ⟪u, T v⟫ := rfl

end RealInner

/-! 9.3 Definition: {lit}`V⁽²⁾`, the vector space of bilinear forms on {lit}`V`. -/

example : Module F (BilinForm F V) := inferInstance

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! 9.4 Definition: matrix of a bilinear form, {lit}`ℳ(β)ⱼ,ₖ = β(eⱼ, eₖ)`. In
mathlib this is {name}`LinearMap.BilinForm.toMatrix`. -/

example (e : Basis ι F V) (β : BilinForm F V) (j k : ι) :
    BilinForm.toMatrix e β j k = β (e j) (e k) :=
  BilinForm.toMatrix_apply e β j k

/-- 9.5 {lit}`β ↦ ℳ(β)` is an isomorphism of {lit}`V⁽²⁾` onto {lit}`Fⁿ,ⁿ`. -/
noncomputable example (e : Basis ι F V) : BilinForm F V ≃ₗ[F] Matrix ι ι F :=
  BilinForm.toMatrix e

/-- 9.5 {lit}`dim V⁽²⁾ = (dim V)²`. -/
theorem finrank_bilinForm [FiniteDimensional F V] :
    finrank F (BilinForm F V) = finrank F V ^ 2 := by
  rw [(BilinForm.toMatrix (Module.finBasis F V)).finrank_eq, Module.finrank_matrix,
    Module.finrank_self, mul_one, Fintype.card_fin, sq]

/-! 9.6 Composition of a bilinear form and an operator. The forms
{lit}`α(u, v) = β(u, Tv)` and {lit}`ρ(u, v) = β(Tu, v)` are mathlib's
{lit}`β.compRight T` and {lit}`β.compLeft T`. -/

example (β : BilinForm F V) (T : V →ₗ[F] V) (u v : V) :
    β.compRight T u v = β u (T v) ∧ β.compLeft T u v = β (T u) v :=
  ⟨rfl, rfl⟩

/-- 9.6 {lit}`ℳ(α) = ℳ(β)ℳ(T)`: expand {lit}`Teₖ` in {lit}`β(eⱼ, Teₖ)`. -/
@[avoiding LinearMap.BilinForm.toMatrix_compRight]
theorem toMatrix_compRight (e : Basis ι F V) (β : BilinForm F V) (T : V →ₗ[F] V) :
    BilinForm.toMatrix e (β.compRight T) = BilinForm.toMatrix e β * LinearMap.toMatrix e e T := by
  ext j k
  rw [BilinForm.toMatrix_apply, BilinForm.compRight_apply, Matrix.mul_apply]
  conv_lhs => rw [← e.sum_repr (T (e k)), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, BilinForm.toMatrix_apply, LinearMap.toMatrix_apply, mul_comm]

/-- 9.6 {lit}`ℳ(ρ) = ℳ(T)ᵗℳ(β)`. -/
@[avoiding LinearMap.BilinForm.toMatrix_compLeft]
theorem toMatrix_compLeft (e : Basis ι F V) (β : BilinForm F V) (T : V →ₗ[F] V) :
    BilinForm.toMatrix e (β.compLeft T) =
      (LinearMap.toMatrix e e T)ᵀ * BilinForm.toMatrix e β := by
  ext j k
  rw [BilinForm.toMatrix_apply, BilinForm.compLeft_apply, Matrix.mul_apply]
  conv_lhs => rw [← e.sum_repr (T (e j)), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, BilinForm.toMatrix_apply,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]

/-- 9.7 Change-of-basis formula: if {lit}`A = ℳ(β, e)`, {lit}`B = ℳ(β, f)` and
{lit}`C = ℳ(I, e, f)` (mathlib's {lit}`f.toMatrix e`), then {lit}`A = CᵗBC`. The
operator {lit}`T` with {lit}`Tfₖ = eₖ` has {lit}`ℳ(T, f) = C`; apply 9.6 twice to
{lit}`β(Tu, Tv)`. -/
@[avoiding LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
theorem change_of_basis (β : BilinForm F V) (e f : Basis ι F V) :
    BilinForm.toMatrix e β = (f.toMatrix e)ᵀ * BilinForm.toMatrix f β * f.toMatrix e := by
  set T : V →ₗ[F] V := f.constr F e with hT
  have hTf : ∀ k, T (f k) = e k := f.constr_basis F e
  have hC : LinearMap.toMatrix f f T = f.toMatrix e := by
    ext j k
    rw [LinearMap.toMatrix_apply, hTf, Basis.toMatrix_apply]
  have hA : BilinForm.toMatrix e β = BilinForm.toMatrix f ((β.compRight T).compLeft T) := by
    ext j k
    rw [BilinForm.toMatrix_apply, BilinForm.toMatrix_apply, BilinForm.compLeft_apply,
      BilinForm.compRight_apply, hTf, hTf]
  rw [hA, toMatrix_compLeft, toMatrix_compRight, hC, Matrix.mul_assoc]

end Matrix

/-! 9.8 Example: the matrices of {lit}`β(p, q) = p(2) · q′(3)` on {lit}`𝒫₂(ℝ)`
with respect to {lit}`1, x − 2, (x − 3)²` and {lit}`1, x, x²`. -/

/-- The list {lit}`1, x − 2, (x − 3)²` in {lit}`𝒫₂(ℝ)`. -/
noncomputable def list_9_8 : Fin 3 → Polynomial.degreeLT ℝ 3 :=
  ![⟨1, by rw [Polynomial.mem_degreeLT]; compute_degree!⟩,
    ⟨Polynomial.X - Polynomial.C 2, by rw [Polynomial.mem_degreeLT]; compute_degree!⟩,
    ⟨(Polynomial.X - Polynomial.C 3) ^ 2, by rw [Polynomial.mem_degreeLT]; compute_degree!⟩]

theorem isBasis_9_8 : LADR.Section_2B.IsBasis ℝ list_9_8 := by
  refine LADR.Section_2C.isBasis_of_linearIndependent_of_card_eq _ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    -- evaluate {lit}`a₀ + a₁(x − 2) + a₂(x − 3)² = 0` at {lit}`2, 3, 4`
    have h (x : ℝ) : a 0 + a 1 * (x - 2) + a 2 * (x - 3) ^ 2 = 0 := by
      have := congrArg (fun p : Polynomial.degreeLT ℝ 3 => (p : Polynomial ℝ).eval x) ha
      simpa [Fin.sum_univ_three, list_9_8] using this
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    intro i
    fin_cases i <;> simp <;> linarith
  · rw [(Polynomial.degreeLTEquiv ℝ 3).finrank_eq, Module.finrank_fin_fun]

/-- {lit}`A = ℳ(β, (1, x − 2, (x − 3)²))`. -/
theorem toMatrix_9_8_A : BilinForm.toMatrix isBasis_9_8.toModuleBasis (bilin_9_2_d 2) =
    !![0, 1, 0; 0, 0, 0; 0, 1, 0] := by
  ext j k
  rw [BilinForm.toMatrix_apply, LADR.Section_2B.IsBasis.toModuleBasis_apply,
    LADR.Section_2B.IsBasis.toModuleBasis_apply, bilin_9_2_d_apply]
  fin_cases j <;> fin_cases k <;>
    simp [list_9_8, Polynomial.derivative_pow]
  norm_num

/-- {lit}`B = ℳ(β, (1, x, x²))`. -/
theorem toMatrix_9_8_B : BilinForm.toMatrix (Polynomial.degreeLT.basis ℝ 3) (bilin_9_2_d 2) =
    !![0, 1, 6; 0, 2, 12; 0, 4, 24] := by
  ext j k
  rw [BilinForm.toMatrix_apply, bilin_9_2_d_apply]
  fin_cases j <;> fin_cases k <;> simp [Polynomial.degreeLT.basis_val] <;> norm_num

/-- {lit}`C = ℳ(I, (1, x − 2, (x − 3)²), (1, x, x²))`. -/
theorem toMatrix_9_8_C :
    (Polynomial.degreeLT.basis ℝ 3).toMatrix isBasis_9_8.toModuleBasis =
      !![1, -2, 9; 0, 1, -6; 0, 0, 1] := by
  have hsq : ((Polynomial.X - Polynomial.C 3) ^ 2 : Polynomial ℝ) =
      Polynomial.X ^ 2 + Polynomial.C (-6) * Polynomial.X + Polynomial.C 9 := by
    rw [show (-6 : ℝ) = -(2 * 3) by norm_num, show (9 : ℝ) = 3 * 3 by norm_num]
    simp only [map_neg, map_mul, Polynomial.C_ofNat]
    ring
  ext j k
  rw [Basis.toMatrix_apply, LADR.Section_2B.IsBasis.toModuleBasis_apply,
    Polynomial.degreeLT.basis_repr]
  fin_cases j <;> fin_cases k <;>
    simp [list_9_8, hsq, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C]

/-- 9.8 The change-of-basis formula {lit}`A = CᵗBC`, checked on the matrices. -/
example : (!![0, 1, 0; 0, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) =
    !![1, -2, 9; 0, 1, -6; 0, 0, 1]ᵀ * !![0, 1, 6; 0, 2, 12; 0, 4, 24] *
      !![1, -2, 9; 0, 1, -6; 0, 0, 1] := by
  rw [← toMatrix_9_8_A, ← toMatrix_9_8_B, ← toMatrix_9_8_C]
  exact change_of_basis _ _ _

/-! # Symmetric Bilinear Forms -/

/-! 9.9 Definition: symmetric bilinear form, {lit}`ρ(u, w) = ρ(w, u)`; mathlib's
{name}`LinearMap.BilinForm.IsSymm`. The set {lit}`V⁽²⁾_sym` of symmetric forms is
{lit}`symmSubmodule` in 9.17. -/

example (ρ : BilinForm F V) : ρ.IsSymm ↔ ∀ u w, ρ u w = ρ w u :=
  BilinForm.isSymm_def

/-! 9.10 Example: symmetric bilinear forms. -/

section RealInner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- 9.10, first bullet: a real inner product is a symmetric bilinear form. -/
example : BilinForm.IsSymm (innerₗ W) :=
  BilinForm.isSymm_def.mpr fun u w => real_inner_comm w u

/-- 9.10, second bullet: {lit}`ρ(u, w) = ⟨u, Tw⟩` is symmetric iff {lit}`T` is
self-adjoint. -/
theorem bilinOfOp_isSymm_iff (T : W →ₗ[ℝ] W) : (bilinOfOp T).IsSymm ↔ T.IsSymmetric := by
  rw [BilinForm.isSymm_def]
  refine ⟨fun h u w => ?_, fun h u w => ?_⟩
  · rw [real_inner_comm]
    simpa using h w u
  · rw [bilinOfOp_apply, bilinOfOp_apply, ← h u w, real_inner_comm]

end RealInner

/-- 9.10, third bullet: {lit}`ρ(S, T) = tr(ST)` on {lit}`ℒ(V)`. -/
noncomputable def traceBilin (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    BilinForm F (V →ₗ[F] V) :=
  (LinearMap.mul F (Module.End F V)).compr₂ (LinearMap.trace F V)

theorem traceBilin_apply (S T : V →ₗ[F] V) :
    traceBilin F V S T = LinearMap.trace F V (S ∘ₗ T) := rfl

/-- {name}`traceBilin` is symmetric, by 8.56. -/
theorem traceBilin_isSymm [FiniteDimensional F V] : (traceBilin F V).IsSymm :=
  BilinForm.isSymm_def.mpr LADR.Section_8D.trace_comp_comm

/-! 9.11 Definition: symmetric matrix, one that equals its transpose; mathlib's
{name}`Matrix.IsSymm`. -/

example {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : A.IsSymm ↔ Aᵀ = A := Iff.rfl

/-- 9.12 (c) ⟹ (a): if {lit}`ℳ(ρ, e)` is symmetric then so is {lit}`ρ`, by expanding
both inputs in the basis. -/
@[avoiding LinearMap.BilinForm.isSymm_iff_basis]
theorem isSymm_of_toMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι F V)
    {ρ : BilinForm F V} (h : (BilinForm.toMatrix e ρ).IsSymm) : ρ.IsSymm := by
  have hjk : ∀ j k, ρ (e j) (e k) = ρ (e k) (e j) := fun j k => by
    rw [← BilinForm.toMatrix_apply e ρ j k, ← BilinForm.toMatrix_apply e ρ k j]
    exact h.apply k j
  have hexp : ∀ u w, ρ u w = ∑ j, ∑ k, e.repr u j * e.repr w k * ρ (e j) (e k) := by
    intro u w
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [BilinForm.isSymm_def]
  intro u w
  rw [hexp u w, hexp w u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hjk j k]
  ring

section TwoNeZero

variable [NeZero (2 : F)]

/-- 9.12 (a) ⟹ (d), by induction on {lit}`n = dim V`. If {lit}`ρ ≠ 0` there is
{lit}`v` with {lit}`ρ(v, v) ≠ 0`; adjoin {lit}`v` to a diagonalizing basis of
{lit}`U = {u : ρ(u, v) = 0}`, which has dimension {lit}`n − 1`. -/
@[avoiding LinearMap.BilinForm.exists_orthogonal_basis]
theorem exists_basis_isDiag_of_isSymm {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hn : finrank F V = n) (ρ : BilinForm F V)
    (hρ : ρ.IsSymm) : ∃ e : Basis (Fin n) F V, (BilinForm.toMatrix e ρ).IsDiag := by
  induction n generalizing V with
  | zero => exact ⟨Module.finBasisOfFinrankEq F V hn, fun i => i.elim0⟩
  | succ n ih =>
    have hsymm := BilinForm.isSymm_def.mp hρ
    by_cases h0 : ρ = 0
    · refine ⟨Module.finBasisOfFinrankEq F V hn, fun i j _ => ?_⟩
      show BilinForm.toMatrix _ ρ i j = 0
      rw [BilinForm.toMatrix_apply, h0, LinearMap.zero_apply, LinearMap.zero_apply]
    -- {lit}`2ρ(u, w) = ρ(u + w, u + w) − ρ(u, u) − ρ(w, w)`
    obtain ⟨v, hv⟩ : ∃ v, ρ v v ≠ 0 := by
      by_contra! hall
      refine h0 (LinearMap.ext₂ fun u w => ?_)
      have h2 : 2 * ρ u w = 0 := by
        have h := hall (u + w)
        simp only [map_add, LinearMap.add_apply, hall, hsymm w u] at h
        linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
    set U := LinearMap.ker (ρ.flip v) with hU
    have hmem : ∀ u : U, ρ u v = 0 := fun u => LinearMap.mem_ker.mp u.2
    have hvU : v ∉ U := fun h => hv (LinearMap.mem_ker.mp h)
    have hdim : finrank F U = n := by
      have hr : finrank F (LinearMap.range (ρ.flip v)) = 1 := by
        rw [LinearMap.range_eq_top.mpr
          (LinearMap.surjective (f := ρ.flip v) fun h => hv (LinearMap.congr_fun h v)),
          finrank_top, Module.finrank_self]
      have := LinearMap.finrank_range_add_finrank_ker (ρ.flip v)
      rw [← hU] at this
      omega
    obtain ⟨e, he⟩ := ih hdim (ρ.restrict U)
      (BilinForm.isSymm_def.mpr fun u w => hsymm u w)
    have hli : LinearIndependent F (Fin.snoc (fun k => (e k : V)) v : Fin (n + 1) → V) := by
      rw [linearIndependent_finSnoc]
      refine ⟨e.linearIndependent.map' U.subtype U.ker_subtype, fun h => hvU ?_⟩
      refine Submodule.span_le.mpr ?_ h
      rintro _ ⟨k, rfl⟩
      exact (e k).2
    have hb := LADR.Section_2C.isBasis_of_linearIndependent_of_card_eq _ hli hn.symm
    refine ⟨hb.toModuleBasis, fun j k hjk => ?_⟩
    show BilinForm.toMatrix _ ρ j k = 0
    rw [BilinForm.toMatrix_apply, LADR.Section_2B.IsBasis.toModuleBasis_apply,
      LADR.Section_2B.IsBasis.toModuleBasis_apply]
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k => rw [Fin.snoc_last, Fin.snoc_castSucc, hsymm]; exact hmem (e k)
    | cast j =>
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hmem (e j)
      | cast k =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        have : BilinForm.toMatrix e (ρ.restrict U) j k = 0 :=
          he fun h : j = k => hjk (congrArg Fin.castSucc h)
        rwa [BilinForm.toMatrix_apply] at this

/-- 9.12 Symmetric bilinear forms are diagonalizable. The following are equivalent:
(a) {lit}`ρ` is symmetric; (b) {lit}`ℳ(ρ, e)` is symmetric for every basis {lit}`e`;
(c) {lit}`ℳ(ρ, e)` is symmetric for some basis {lit}`e`; (d) {lit}`ℳ(ρ, e)` is
diagonal for some basis {lit}`e`. -/
theorem tfae_isSymm [FiniteDimensional F V] (ρ : BilinForm F V) :
    [ρ.IsSymm,
      ∀ e : Basis (Fin (finrank F V)) F V, (BilinForm.toMatrix e ρ).IsSymm,
      ∃ e : Basis (Fin (finrank F V)) F V, (BilinForm.toMatrix e ρ).IsSymm,
      ∃ e : Basis (Fin (finrank F V)) F V, (BilinForm.toMatrix e ρ).IsDiag].TFAE := by
  tfae_have 1 → 2 := by
    intro h e
    ext j k
    rw [Matrix.transpose_apply, BilinForm.toMatrix_apply, BilinForm.toMatrix_apply]
    exact BilinForm.isSymm_def.mp h (e k) (e j)
  tfae_have 2 → 3 := fun h => ⟨Module.finBasis F V, h _⟩
  tfae_have 3 → 1 := fun ⟨e, he⟩ => isSymm_of_toMatrix_isSymm e he
  tfae_have 4 → 3 := fun ⟨e, he⟩ => ⟨e, he.isSymm⟩
  tfae_have 1 → 4 := exists_basis_isDiag_of_isSymm rfl ρ
  tfae_finish

end TwoNeZero

/-- 9.13 On a real inner product space, a symmetric bilinear form has a diagonal
matrix with respect to some orthonormal basis. With {lit}`B = ℳ(ρ, f)` for an
orthonormal basis {lit}`f`, the operator {lit}`T` with {lit}`ℳ(T, f) = B` is
self-adjoint, so the real spectral theorem (7.29) gives an orthonormal {lit}`e` with
{lit}`C⁻¹BC = ℳ(T, e)` diagonal, where {lit}`C = ℳ(I, e, f)`. Since {lit}`e`, {lit}`f`
are orthonormal, {lit}`C⁻¹ = Cᵗ`, and {lit}`CᵗBC = ℳ(ρ, e)` by 9.7. -/
@[avoiding LinearMap.IsSymmetric.eigenvectorBasis]
theorem exists_orthonormalBasis_isDiag {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (ρ : BilinForm ℝ W) (hρ : ρ.IsSymm) :
    ∃ e : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W,
      (BilinForm.toMatrix e.toBasis ρ).IsDiag := by
  set f := stdOrthonormalBasis ℝ W
  set B := BilinForm.toMatrix f.toBasis ρ with hB
  have h12 := (tfae_isSymm ρ).out 1 2
  have hBsymm : Bᵀ = B := h12.mp hρ f.toBasis
  set T : W →ₗ[ℝ] W := Matrix.toLin f.toBasis f.toBasis B with hT
  have hTB : LinearMap.toMatrix f.toBasis f.toBasis T = B := LinearMap.toMatrix_toLin _ _ B
  have hTsa : T.IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
    refine (LinearMap.toMatrix f.toBasis f.toBasis).injective ?_
    show LinearMap.toMatrix f.toBasis f.toBasis T∗ = _
    rw [LADR.Section_7A.toMatrix_adjoint_eq_conjTranspose, hTB,
      Matrix.conjTranspose_eq_transpose_of_trivial, hBsymm]
  obtain ⟨e, μ, -, he⟩ :=
    LADR.Section_7B.exists_orthonormalBasis_eigenvectors_antitone T hTsa
  have hC : e.toBasis.toMatrix f.toBasis = (f.toBasis.toMatrix e.toBasis)ᵀ := by
    ext j k
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact real_inner_comm _ _
  refine ⟨e, ?_⟩
  rw [change_of_basis ρ e.toBasis f.toBasis, ← hC, ← hB, ← hTB,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  intro j k hjk
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, he k, map_smul,
    Finsupp.smul_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, e.orthonormal.2 hjk, smul_zero]

/-! # Alternating Bilinear Forms -/

/-! 9.14 Definition: alternating bilinear form, {lit}`α(v, v) = 0` for all {lit}`v`;
mathlib's {name}`LinearMap.BilinForm.IsAlt`. The set {lit}`V⁽²⁾_alt` of alternating
forms is {lit}`altSubmodule` in 9.17. -/

example (α : BilinForm F V) : α.IsAlt ↔ ∀ v, α v v = 0 := Iff.rfl

/-! 9.15 Example: alternating bilinear forms. -/

/-- 9.15, second bullet: {lit}`α(u, w) = φ(u)τ(w) − φ(w)τ(u)` for {lit}`φ, τ ∈ V'`. -/
def altOfDualPair (φ τ : Dual F V) : BilinForm F V :=
  bilinOfDualPair φ τ - bilinOfDualPair τ φ

theorem altOfDualPair_apply (φ τ : Dual F V) (u w : V) :
    altOfDualPair φ τ u w = φ u * τ w - φ w * τ u := by
  rw [altOfDualPair, LinearMap.sub_apply, LinearMap.sub_apply, bilinOfDualPair_apply,
    bilinOfDualPair_apply, mul_comm (τ u)]

theorem altOfDualPair_isAlt (φ τ : Dual F V) : (altOfDualPair φ τ).IsAlt := fun v => by
  rw [altOfDualPair_apply, sub_self]

/-- 9.15, first bullet: {lit}`α(x, y) = x₁y₂ − x₂y₁ + x₁y₃ − x₃y₁` on {lit}`Fⁿ`,
{lit}`n ≥ 3` (written {lit}`n + 3` here). -/
def alt_9_15 (F : Type*) [Field F] (n : ℕ) : BilinForm F (Fin (n + 3) → F) :=
  altOfDualPair (LinearMap.proj 0) (LinearMap.proj 1) +
    altOfDualPair (LinearMap.proj 0) (LinearMap.proj 2)

theorem alt_9_15_apply {n : ℕ} (x y : Fin (n + 3) → F) :
    alt_9_15 F n x y = x 0 * y 1 - x 1 * y 0 + x 0 * y 2 - x 2 * y 0 := by
  simp only [alt_9_15, LinearMap.add_apply, altOfDualPair_apply, LinearMap.proj_apply]
  ring

theorem alt_9_15_isAlt (n : ℕ) : (alt_9_15 F n).IsAlt :=
  (altOfDualPair_isAlt _ _).add (altOfDualPair_isAlt _ _)

section TwoNeZero

variable [NeZero (2 : F)]

/-- 9.16 A bilinear form {lit}`α` is alternating iff {lit}`α(u, w) = −α(w, u)` for all
{lit}`u, w`. -/
@[avoiding LinearMap.BilinForm.IsAlt.neg_eq]
theorem isAlt_iff_eq_neg (α : BilinForm F V) : α.IsAlt ↔ ∀ u w, α u w = -α w u := by
  constructor
  · intro h u w
    -- expand {lit}`0 = α(u + w, u + w)`
    have h0 : α (u + w) (u + w) = 0 := h (u + w)
    simp only [map_add, LinearMap.add_apply, h.self_eq_zero] at h0
    linear_combination h0
  · intro h v
    have h2 : 2 * α v v = 0 := by linear_combination h v v
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

end TwoNeZero

/-! 9.17 {lit}`V⁽²⁾ = V⁽²⁾_sym ⊕ V⁽²⁾_alt`. -/

/-- The subspace {lit}`V⁽²⁾_sym` of symmetric bilinear forms on {lit}`V`. -/
def symmSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Submodule F (BilinForm F V) where
  carrier := {ρ | ρ.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := BilinForm.isSymm_zero
  smul_mem' c _ h := BilinForm.IsSymm.smul c h

/-- The subspace {lit}`V⁽²⁾_alt` of alternating bilinear forms on {lit}`V`. -/
def altSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Submodule F (BilinForm F V) where
  carrier := {α | α.IsAlt}
  add_mem' ha hb := ha.add hb
  zero_mem' := BilinForm.isAlt_zero
  smul_mem' c _ h := BilinForm.IsAlt.smul c h

@[simp] theorem mem_symmSubmodule {ρ : BilinForm F V} : ρ ∈ symmSubmodule F V ↔ ρ.IsSymm :=
  Iff.rfl

@[simp] theorem mem_altSubmodule {α : BilinForm F V} : α ∈ altSubmodule F V ↔ α.IsAlt :=
  Iff.rfl

section TwoNeZero

variable [NeZero (2 : F)]

/-- 9.17 {lit}`V⁽²⁾ = V⁽²⁾_sym ⊕ V⁽²⁾_alt`. -/
theorem isCompl_symm_alt : IsCompl (symmSubmodule F V) (altSubmodule F V) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  constructor
  · -- {lit}`β(u, w) = −β(w, u) = −β(u, w)`, so {lit}`β = 0`
    rw [Submodule.disjoint_def]
    intro β hs ha
    refine LinearMap.ext₂ fun u w => ?_
    have h : 2 * β u w = 0 := by
      linear_combination (isAlt_iff_eq_neg β).mp ha u w + BilinForm.isSymm_def.mp hs u w
    exact (mul_eq_zero.mp h).resolve_left h2
  · -- {lit}`β = ρ + α`, {lit}`ρ(u, w) = (β(u, w) + β(w, u))/2`, {lit}`α(u, w) = (β(u, w) − β(w, u))/2`
    rw [codisjoint_iff_le_sup]
    intro β _
    refine Submodule.mem_sup.mpr ⟨(2⁻¹ : F) • (β + β.flip), ?_, (2⁻¹ : F) • (β - β.flip), ?_, ?_⟩
    · refine Submodule.smul_mem _ _ (BilinForm.isSymm_def.mpr fun u w => ?_)
      simp only [LinearMap.add_apply, BilinForm.flip_apply, add_comm]
    · refine Submodule.smul_mem _ _ fun v => ?_
      simp only [LinearMap.sub_apply, BilinForm.flip_apply, sub_self]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul F β, smul_smul, inv_mul_cancel₀ h2, one_smul]

end TwoNeZero

/-! # Quadratic Forms -/

/-- 9.18 Definition: a function {lit}`q : V → F` is a quadratic form if
{lit}`q = q_β` for some bilinear form {lit}`β`, where {lit}`q_β(v) = β(v, v)`. -/
def IsQuadraticForm (q : V → F) : Prop := ∃ β : BilinForm F V, ∀ v, q v = β v v

/-- In mathlib {lit}`q_β` is {name}`LinearMap.BilinMap.toQuadraticMap`. -/
example (β : BilinForm F V) (v : V) : β.toQuadraticMap v = β v v := rfl

/-- {lit}`q_β = 0` if and only if {lit}`β` is alternating. -/
example (β : BilinForm F V) : (∀ v, β v v = 0) ↔ β.IsAlt := Iff.rfl

/-! 9.19 Example: quadratic form. -/

/-- 9.19 {lit}`β(x, y) = x₁y₁ − 4x₁y₂ + 8x₁y₃ − 3x₃y₃` on {lit}`ℝ³`. -/
noncomputable def bilin_9_19 : BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' !![1, -4, 8; 0, 0, 0; 0, 0, -3]

theorem bilin_9_19_apply (x y : Fin 3 → ℝ) :
    bilin_9_19 x y = x 0 * y 0 - 4 * x 0 * y 1 + 8 * x 0 * y 2 - 3 * x 2 * y 2 := by
  rw [bilin_9_19, toBilin'_apply]
  simp [Fin.sum_univ_three]
  ring

/-- 9.19 The quadratic form {lit}`q(x) = x₁² − 4x₁x₂ + 8x₁x₃ − 3x₃²`. -/
def quad_9_19 (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 - 4 * x 0 * x 1 + 8 * x 0 * x 2 - 3 * x 2 ^ 2

theorem quad_9_19_eq (x : Fin 3 → ℝ) : quad_9_19 x = bilin_9_19 x x := by
  rw [bilin_9_19_apply, quad_9_19]
  ring

/-- 9.20 Quadratic forms on {lit}`Fⁿ`: {lit}`q` is a quadratic form iff
{lit}`q(x) = ∑ₖ ∑ⱼ Aⱼ,ₖ xⱼ xₖ` for some numbers {lit}`Aⱼ,ₖ`. -/
theorem isQuadraticForm_iff_exists_matrix {n : ℕ} (q : (Fin n → F) → F) :
    IsQuadraticForm q ↔
      ∃ A : Matrix (Fin n) (Fin n) F, ∀ x, q x = ∑ j, ∑ k, A j k * x j * x k := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨BilinForm.toMatrix' β, fun x => ?_⟩
    rw [hβ, ← toBilin'_apply, Matrix.toBilin'_toMatrix']
  · rintro ⟨A, hA⟩
    exact ⟨Matrix.toBilin' A, fun x => by rw [hA, toBilin'_apply]⟩

section TwoNeZero

variable [NeZero (2 : F)]

/-- 9.21 Characterizations of quadratic forms. For {lit}`q : V → F` the following are
equivalent: (a) {lit}`q` is a quadratic form; (b) {lit}`q = q_ρ` for a unique
symmetric bilinear form {lit}`ρ`; (c) {lit}`q(λv) = λ²q(v)`, and
{lit}`(u, w) ↦ q(u + w) − q(u) − q(w)` is a symmetric bilinear form; (d)
{lit}`q(2v) = 4q(v)`, and the same function is a symmetric bilinear form. -/
@[avoiding QuadraticMap.associated]
theorem tfae_isQuadraticForm (q : V → F) :
    [IsQuadraticForm q,
      ∃! ρ : BilinForm F V, ρ.IsSymm ∧ ∀ v, q v = ρ v v,
      (∀ (γ : F) (v : V), q (γ • v) = γ ^ 2 * q v) ∧
        ∃ ρ : BilinForm F V, ρ.IsSymm ∧ ∀ u w, ρ u w = q (u + w) - q u - q w,
      (∀ v : V, q ((2 : F) • v) = 4 * q v) ∧
        ∃ ρ : BilinForm F V, ρ.IsSymm ∧ ∀ u w, ρ u w = q (u + w) - q u - q w].TFAE := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  tfae_have 1 → 2 := by
    rintro ⟨β, hβ⟩
    -- {lit}`β = ρ + α` by 9.17, so {lit}`q_β = q_ρ`
    obtain ⟨ρ, hρ, α, hα, rfl⟩ :=
      Submodule.mem_sup.mp ((isCompl_symm_alt (F := F) (V := V)).sup_eq_top ▸
        Submodule.mem_top (x := β))
    refine ⟨ρ, ⟨hρ, fun v => ?_⟩, fun ρ' ⟨hρ', hq⟩ => ?_⟩
    · rw [hβ, LinearMap.add_apply, LinearMap.add_apply, hα v, add_zero]
    · -- {lit}`ρ' − ρ` is symmetric and alternating
      refine sub_eq_zero.mp (Submodule.disjoint_def.mp isCompl_symm_alt.disjoint _
        (Submodule.sub_mem _ hρ' hρ) fun v => ?_)
      rw [LinearMap.sub_apply, LinearMap.sub_apply, ← hq, hβ, LinearMap.add_apply,
        LinearMap.add_apply, hα v, add_zero, sub_self]
  tfae_have 2 → 3 := by
    rintro ⟨ρ, ⟨hρ, hq⟩, -⟩
    refine ⟨fun γ v => ?_, (2 : F) • ρ, BilinForm.IsSymm.smul 2 hρ, fun u w => ?_⟩
    · simp only [hq, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [hq, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination BilinForm.isSymm_def.mp hρ u w
  tfae_have 3 → 4 := fun ⟨h, hρ⟩ => ⟨fun v => by rw [h]; norm_num, hρ⟩
  tfae_have 4 → 1 := by
    rintro ⟨h4, ρ, -, hρ⟩
    refine ⟨(2⁻¹ : F) • ρ, fun v => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hρ, ← two_smul F v, h4, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ h2]
    ring
  tfae_finish

end TwoNeZero

/-- Axler's quadratic forms are exactly mathlib's {name}`QuadraticForm`s. -/
theorem isQuadraticForm_iff_exists_quadraticForm [Invertible (2 : F)] (q : V → F) :
    IsQuadraticForm q ↔ ∃ Q : QuadraticForm F V, ⇑Q = q := by
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β.toQuadraticMap, funext fun v => (hβ v).symm⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨QuadraticMap.associated Q, fun v => (QuadraticMap.associated_eq_self_apply F Q v).symm⟩

/-! 9.22 Example: symmetric bilinear form associated with a quadratic form. -/

/-- 9.22 {lit}`ρ(x, y) = x₁y₁ − 2x₁y₂ − 2x₂y₁ + 4x₁y₃ + 4x₃y₁ − 3x₃y₃` on {lit}`ℝ³`. -/
noncomputable def bilin_9_22 : BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' !![1, -2, 4; -2, 0, 0; 4, 0, -3]

theorem bilin_9_22_apply (x y : Fin 3 → ℝ) :
    bilin_9_22 x y = x 0 * y 0 - 2 * x 0 * y 1 - 2 * x 1 * y 0 + 4 * x 0 * y 2
      + 4 * x 2 * y 0 - 3 * x 2 * y 2 := by
  rw [bilin_9_22, toBilin'_apply]
  simp [Fin.sum_univ_three]
  ring

/-- 9.22 {lit}`ρ` is symmetric and {lit}`q = q_ρ` for the {lit}`q` of 9.19, whereas the
{lit}`β` of 9.19 is not symmetric. -/
theorem bilin_9_22_spec : bilin_9_22.IsSymm ∧ (∀ x, quad_9_19 x = bilin_9_22 x x) ∧
    ¬ bilin_9_19.IsSymm := by
  refine ⟨BilinForm.isSymm_def.mpr fun x y => ?_, fun x => ?_, fun h => ?_⟩
  · rw [bilin_9_22_apply, bilin_9_22_apply]
    ring
  · rw [bilin_9_22_apply, quad_9_19]
    ring
  · have := BilinForm.isSymm_def.mp h ![1, 0, 0] ![0, 1, 0]
    simp [bilin_9_19_apply] at this

/-- The computation in the proof of 9.23: if {lit}`ℳ(ρ, e)` is diagonal then
{lit}`ρ(x, x) = λ₁x₁² + ⋯ + λₙxₙ²` with {lit}`λₖ = ρ(eₖ, eₖ)`. -/
theorem apply_self_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι F V)
    {ρ : BilinForm F V} (h : (BilinForm.toMatrix e ρ).IsDiag) (x : ι → F) :
    ρ (∑ k, x k • e k) (∑ k, x k • e k) = ∑ k, ρ (e k) (e k) * x k ^ 2 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k _ fun h => absurd (Finset.mem_univ k) h]
  · ring
  · intro j _ hjk
    simp [← BilinForm.toMatrix_apply e, h hjk]

/-- 9.23 (a) Diagonalization of a quadratic form: there are a basis {lit}`e₁, …, eₙ`
of {lit}`V` and {lit}`λ₁, …, λₙ ∈ F` with
{lit}`q(x₁e₁ + ⋯ + xₙeₙ) = λ₁x₁² + ⋯ + λₙxₙ²`. -/
theorem IsQuadraticForm.exists_basis [NeZero (2 : F)] [FiniteDimensional F V] {q : V → F}
    (hq : IsQuadraticForm q) :
    ∃ (e : Basis (Fin (finrank F V)) F V) (γ : Fin (finrank F V) → F),
      ∀ x : Fin (finrank F V) → F, q (∑ k, x k • e k) = ∑ k, γ k * x k ^ 2 := by
  obtain ⟨ρ, ⟨hρ, hqρ⟩, -⟩ := ((tfae_isQuadraticForm q).out 1 2).mp hq
  obtain ⟨e, he⟩ := ((tfae_isSymm ρ).out 1 4).mp hρ
  exact ⟨e, fun k => ρ (e k) (e k), fun x => by rw [hqρ, apply_self_of_isDiag e he]⟩

/-- 9.23 (b) On a real inner product space the basis in (a) can be chosen
orthonormal. -/
theorem IsQuadraticForm.exists_orthonormalBasis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {q : W → ℝ} (hq : IsQuadraticForm q) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W) (γ : Fin (finrank ℝ W) → ℝ),
      ∀ x : Fin (finrank ℝ W) → ℝ, q (∑ k, x k • e k) = ∑ k, γ k * x k ^ 2 := by
  obtain ⟨ρ, ⟨hρ, hqρ⟩, -⟩ := ((tfae_isQuadraticForm q).out 1 2).mp hq
  obtain ⟨e, he⟩ := exists_orthonormalBasis_isDiag ρ hρ
  refine ⟨e, fun k => ρ (e k) (e k), fun x => ?_⟩
  have := apply_self_of_isDiag e.toBasis he x
  rwa [OrthonormalBasis.coe_toBasis, ← hqρ] at this

/-! # Exercises 9A -/

/-- 9A.1 If {lit}`β` is a bilinear form on {lit}`F`, then there is {lit}`c ∈ F` with
{lit}`β(x, y) = cxy`. -/
theorem exercise_9A_1 (β : BilinForm F F) : ∃ c : F, ∀ x y : F, β x y = c * x * y := by
  sorry

/-- 9A.2 With {lit}`n = dim V`, every bilinear form on {lit}`V` has the form of the
last bullet of Example 9.2. -/
theorem exercise_9A_2 [FiniteDimensional F V] (β : BilinForm F V) :
    ∃ φ τ : Fin (finrank F V) → Dual F V, ∀ u v, β u v = ∑ i, φ i u * τ i v := by
  sorry

/-- 9A.3 If a bilinear form {lit}`β` on {lit}`V` is also a linear functional on
{lit}`V × V`, then {lit}`β = 0`. -/
theorem exercise_9A_3 (β : BilinForm F V)
    (h : IsLinearMap F (fun p : V × V => β p.1 p.2)) : β = 0 := by
  sorry

/-- 9A.4 On a real inner product space, every bilinear form is
{lit}`β(u, v) = ⟨u, Tv⟩` for a unique operator {lit}`T`. -/
theorem exercise_9A_4 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (β : BilinForm ℝ W) :
    ∃! T : W →ₗ[ℝ] W, ∀ u v, β u v = ⟪u, T v⟫ := by
  sorry

/-- 9A.5 With {lit}`T` the operator of 9A.4, {lit}`β` is an inner product on {lit}`V`
iff {lit}`T` is an invertible positive operator. -/
theorem exercise_9A_5 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (β : BilinForm ℝ W) (T : W →ₗ[ℝ] W)
    (hT : ∀ u v, β u v = ⟪u, T v⟫) :
    (∃ core : InnerProductSpace.Core ℝ W, ∀ u v, core.inner u v = β u v) ↔
      T.IsPositive ∧ Function.Bijective T := by
  sorry

/-- 9A.6 Prove or give a counterexample: if {lit}`ρ` is a symmetric bilinear form on
{lit}`V`, then {lit}`{v ∈ V : ρ(v, v) = 0}` is a subspace of {lit}`V`. -/
def exercise_9A_6 (K : Type u) [Field K] [NeZero (2 : K)] :
    Decidable (∀ (E : Type u) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (ρ : BilinForm K E), ρ.IsSymm →
        ∃ U : Submodule K E, (U : Set E) = {v | ρ v v = 0}) := by
  sorry

/-! 9A.7 Explain why the proof of 9.13 fails if the hypothesis that {lit}`𝐅 = ℝ` is
dropped. (A question about a proof; nothing to state in Lean.) -/

/-- 9A.8: the formula for {lit}`dim V⁽²⁾_sym` in terms of {lit}`n = dim V`, to be
found. -/
def dimSymm_9A_8 (n : ℕ) : ℕ := sorry

/-- 9A.8: the formula for {lit}`dim V⁽²⁾_alt` in terms of {lit}`n = dim V`, to be
found. -/
def dimAlt_9A_8 (n : ℕ) : ℕ := sorry

/-- 9A.8 -/
theorem exercise_9A_8 [NeZero (2 : F)] [FiniteDimensional F V] :
    finrank F (symmSubmodule F V) = dimSymm_9A_8 (finrank F V) ∧
      finrank F (altSubmodule F V) = dimAlt_9A_8 (finrank F V) := by
  sorry

/-- 9A.9: the space {lit}`V = {p ∈ 𝒫ₙ(ℝ) : p(0) = p(1)}`. -/
noncomputable def V_9A_9 (n : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLT ℝ (n + 1) ⊓ LinearMap.eqLocus (Polynomial.leval 0) (Polynomial.leval 1)

/-- 9A.9 {lit}`α(p, q) = ∫₀¹ pq′` is an alternating bilinear form on {lit}`V`. -/
theorem exercise_9A_9 (n : ℕ) :
    ∃ α : BilinForm ℝ (V_9A_9 n),
      (∀ p q : V_9A_9 n, α p q = ∫ x in (0 : ℝ)..1,
        (p : Polynomial ℝ).eval x * (Polynomial.derivative (q : Polynomial ℝ)).eval x) ∧
      α.IsAlt := by
  sorry

/-- 9A.10: the space {lit}`V = {p ∈ 𝒫ₙ(ℝ) : p(0) = p(1) and p′(0) = p′(1)}`. -/
noncomputable def V_9A_10 (n : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  V_9A_9 n ⊓ LinearMap.eqLocus (Polynomial.leval 0 ∘ₗ Polynomial.derivative)
    (Polynomial.leval 1 ∘ₗ Polynomial.derivative)

/-- 9A.10 {lit}`ρ(p, q) = ∫₀¹ pq″` is a symmetric bilinear form on {lit}`V`. -/
theorem exercise_9A_10 (n : ℕ) :
    ∃ ρ : BilinForm ℝ (V_9A_10 n),
      (∀ p q : V_9A_10 n, ρ p q = ∫ x in (0 : ℝ)..1, (p : Polynomial ℝ).eval x *
        (Polynomial.derivative (Polynomial.derivative (q : Polynomial ℝ))).eval x) ∧
      ρ.IsSymm := by
  sorry

end LADR.Section_9A
