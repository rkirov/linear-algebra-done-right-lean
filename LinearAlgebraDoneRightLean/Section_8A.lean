module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.TFAE
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_3A
public import LinearAlgebraDoneRightLean.Section_3B
public import LinearAlgebraDoneRightLean.Section_5A
public import LinearAlgebraDoneRightLean.Section_5B
public import LinearAlgebraDoneRightLean.Section_5C
public import LinearAlgebraDoneRightLean.Section_5D
public import LinearAlgebraDoneRightLean.Section_7A
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 8A: Generalized Eigenvectors and Nilpotent Operators
-/

@[expose] public section

namespace LADR.Section_8A

open LADR.Section_2B (IsBasis)
open LADR.Section_3D (IsInvertible)
open LADR.Section_5A (InvariantUnder tfae_isEigenvalue)
open LADR.Section_5B (isEigenvalue_iff_isRoot aeval_eq_zero_iff_minpoly_dvd
  minpoly_eq_prod_roots)
open Module.End (HasEigenvalue HasEigenvector maxGenEigenspace mem_maxGenEigenspace)
open LADR.Section_3C (matrixOf)
open LADR.Section_5C (IsUpperTriangular exists_upperTriangular_iff_minpoly_eq_prod
  isEigenvalue_iff_diag aeval_prod_diag_eq_zero)
open LADR.Section_5D (IsDiagonalizable)
open LinearMap (ker range)
open Module (Finite finrank)
open Polynomial (aeval)

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Null Spaces of Powers of an Operator -/

/-! 8.1 Sequence of increasing null spaces:
{lit}`{0} = null T⁰ ⊆ null T¹ ⊆ ⋯ ⊆ null Tᵏ ⊆ null Tᵏ⁺¹ ⊆ ⋯`. -/

theorem ker_pow_le_ker_pow_succ (T : V →ₗ[F] V) (k : ℕ) :
    ker (T ^ k) ≤ ker (T ^ (k + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [pow_succ', Module.End.mul_apply, hv, map_zero]

/-- 8.1, iterated: {lit}`null Tʲ ⊆ null Tᵏ` whenever {lit}`j ≤ k`. -/
theorem ker_pow_mono (T : V →ₗ[F] V) {j k : ℕ} (h : j ≤ k) :
    ker (T ^ j) ≤ ker (T ^ k) :=
  monotone_nat_of_le_succ (ker_pow_le_ker_pow_succ T) h

/-! 8.2 Equality in the sequence of null spaces: if
{lit}`null Tᵐ = null Tᵐ⁺¹` then {lit}`null Tᵐ = null Tᵐ⁺ᵏ` for every {lit}`k`.

Axler's proof: if {lit}`v ∈ null Tᵐ⁺ᵏ⁺¹` then {lit}`Tᵏv ∈ null Tᵐ⁺¹ = null Tᵐ`,
so {lit}`v ∈ null Tᵐ⁺ᵏ`. -/

@[avoiding Module.End.ker_pow_constant]
theorem ker_pow_stabilizes (T : V →ₗ[F] V) {m : ℕ}
    (h : ker (T ^ m) = ker (T ^ (m + 1))) (k : ℕ) :
    ker (T ^ (m + k)) = ker (T ^ m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    refine le_antisymm ?_ (ker_pow_le_ker_pow_succ T (m + k))
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h1 : (T ^ k) v ∈ ker (T ^ (m + 1)) := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add,
        show m + 1 + k = m + (k + 1) by omega]
      exact hv
    rw [← h, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add] at h1
    exact h1

/-! 8.3 Null spaces stop growing: {lit}`null T^{dim V} = null T^{dim V + 1} = ⋯`.

Axler's proof: otherwise, by 8.1 and 8.2, the chain
{lit}`{0} = null T⁰ ⊊ ⋯ ⊊ null T^{dim V + 1}` is strict, so its last term has
dimension at least {lit}`dim V + 1`. -/

@[avoiding Module.End.ker_pow_eq_ker_pow_finrank_of_le, Module.End.ker_pow_constant]
theorem ker_pow_eq_ker_pow_finrank [Finite F V] (T : V →ₗ[F] V) (k : ℕ) :
    ker (T ^ (finrank F V + k)) = ker (T ^ finrank F V) := by
  set n := finrank F V with hn
  refine ker_pow_stabilizes T ?_ k
  by_contra hne
  have hstrict : ∀ j ≤ n, ker (T ^ j) < ker (T ^ (j + 1)) := by
    intro j hj
    refine lt_of_le_of_ne (ker_pow_le_ker_pow_succ T j) fun hj' => hne ?_
    have h1 := ker_pow_stabilizes T hj' (n - j)
    have h2 := ker_pow_stabilizes T hj' (n + 1 - j)
    rw [show j + (n - j) = n by omega] at h1
    rw [show j + (n + 1 - j) = n + 1 by omega] at h2
    rw [h1, h2]
  have hdim : ∀ j ≤ n + 1, j ≤ finrank F (ker (T ^ j)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := Submodule.finrank_lt_finrank_of_lt (hstrict j (by omega))
      have h2 := ih (by omega)
      omega
  have h1 := hdim (n + 1) le_rfl
  have h2 := Submodule.finrank_le (ker (T ^ (n + 1)))
  omega

/-- 8.1 and 8.3 together: {lit}`null Tᵏ ⊆ null T^{dim V}` for every {lit}`k`. -/
theorem ker_pow_le_ker_pow_finrank [Finite F V] (T : V →ₗ[F] V) (k : ℕ) :
    ker (T ^ k) ≤ ker (T ^ finrank F V) := by
  rcases le_or_gt k (finrank F V) with h | h
  · exact ker_pow_mono T h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact (ker_pow_eq_ker_pow_finrank T j).le

/-! 8.5 First step of 8.4: {lit}`(null T^{dim V}) ∩ (range T^{dim V}) = {0}`.

If {lit}`v = Tⁿu` lies in both ({lit}`n = dim V`), then {lit}`T²ⁿu = Tⁿv = 0`, so
{lit}`Tⁿu = 0` by 8.3. -/

theorem disjoint_ker_range_pow_finrank [Finite F V] (T : V →ₗ[F] V) :
    Disjoint (ker (T ^ finrank F V)) (range (T ^ finrank F V)) := by
  set n := finrank F V with hn
  rw [Submodule.disjoint_def]
  rintro v hker ⟨u, rfl⟩
  rw [LinearMap.mem_ker] at hker
  have hu : (T ^ (n + n)) u = 0 := by rw [pow_add, Module.End.mul_apply]; exact hker
  have hkk : ker (T ^ (n + n)) = ker (T ^ n) := ker_pow_eq_ker_pow_finrank T n
  have hmem : u ∈ ker (T ^ n) := by rw [← hkk, LinearMap.mem_ker]; exact hu
  rw [LinearMap.mem_ker] at hmem
  exact hmem

/-! 8.4 {lit}`V = null T^{dim V} ⊕ range T^{dim V}`: the intersection is trivial
(8.5), and the fundamental theorem of linear maps (3.21) gives the dimension. -/

theorem isCompl_ker_range_pow_finrank [Finite F V] (T : V →ₗ[F] V) :
    IsCompl (ker (T ^ finrank F V)) (range (T ^ finrank F V)) := by
  set n := finrank F V with hn
  have hdis : Disjoint (ker (T ^ n)) (range (T ^ n)) :=
    disjoint_ker_range_pow_finrank T
  refine ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hdis)⟩
  exact (LADR.Section_3B.finrank_ker_add_finrank_range (T ^ n)).ge

/-! 8.6 Example: {lit}`F³ = null T³ ⊕ range T³` for
{lit}`T(z₁, z₂, z₃) = (4z₂, 0, 5z₃)`, although {lit}`null T + range T` is not a
direct sum; {lit}`T³(z₁, z₂, z₃) = (0, 0, 125z₃)`. -/

def T_8_6 (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] (Fin 3 → F) where
  toFun v := ![4 * v 1, 0, 5 * v 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

theorem T_8_6_pow_three (F : Type*) [Field F] (v : Fin 3 → F) :
    ((T_8_6 F) ^ 3) v = ![0, 0, 125 * v 2] := by
  funext i
  fin_cases i <;> simp [pow_succ, Module.End.mul_apply, T_8_6]
  all_goals ring

-- {lit}`(1, 0, 0)` lies in both {lit}`null T` and {lit}`range T`, so
-- {lit}`null T + range T` is not a direct sum.
example : ¬ Disjoint (ker (T_8_6 ℝ)) (range (T_8_6 ℝ)) := by
  rw [Submodule.disjoint_def]
  intro h
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ ker (T_8_6 ℝ) := by
    rw [LinearMap.mem_ker]; funext i; fin_cases i <;> simp [T_8_6]
  have h2 : (![1, 0, 0] : Fin 3 → ℝ) ∈ range (T_8_6 ℝ) :=
    ⟨![0, 1 / 4, 0], by funext i; fin_cases i <;> simp [T_8_6]⟩
  have := h _ h1 h2
  have h0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := by rw [this]; rfl
  simp at h0

-- However {lit}`F³ = null T³ ⊕ range T³` (this is 8.4 at exponent {lit}`3`).
example : IsCompl (ker ((T_8_6 ℝ) ^ 3)) (range ((T_8_6 ℝ) ^ 3)) := by
  have h := isCompl_ker_range_pow_finrank (T_8_6 ℝ)
  have hdim : finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  rwa [hdim] at h

/-! # Generalized Eigenvectors -/

/-! 8.8 Definition: generalized eigenvector.

A vector {lit}`v ≠ 0` with {lit}`(T − λI)ᵏv = 0` for some positive integer
{lit}`k`. The set of such vectors together with {lit}`0` is mathlib's
{name}`Module.End.maxGenEigenspace`, Axler's {lit}`G(λ, T)` (8.19). -/

def IsGeneralizedEigenvector (T : V →ₗ[F] V) (γ : F) (v : V) : Prop :=
  v ≠ 0 ∧ v ∈ maxGenEigenspace T γ

theorem isGeneralizedEigenvector_iff_exists_pow (T : V →ₗ[F] V) (γ : F) (v : V) :
    IsGeneralizedEigenvector T γ v ↔
      v ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ((T - γ • (1 : Module.End F V)) ^ k) v = 0 := by
  unfold IsGeneralizedEigenvector
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨hv, k, hk⟩
    refine ⟨hv, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [pow_zero, Module.End.one_apply] at hk
      exact absurd hk hv
    · exact ⟨k, hpos, hk⟩
  · rintro ⟨hv, k, _, hk⟩
    exact ⟨hv, k, hk⟩

/-! Margin note to 8.8: {lit}`v ∈ G(λ, T)` iff {lit}`(T − λI)^{dim V}v = 0`, by
8.1 and 8.3 applied to {lit}`T − λI`. -/

@[avoiding Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
  Module.End.ker_pow_le_ker_pow_finrank]
theorem mem_maxGenEigenspace_iff_pow_finrank [Finite F V] (T : V →ₗ[F] V) (γ : F)
    (v : V) :
    v ∈ maxGenEigenspace T γ ↔
      ((T - γ • (1 : Module.End F V)) ^ finrank F V) v = 0 := by
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩
    exact LinearMap.mem_ker.mp (ker_pow_le_ker_pow_finrank _ k (LinearMap.mem_ker.mpr hk))
  · intro h
    exact ⟨_, h⟩

/-- Generalized eigenvectors of a restriction {lit}`T|_W` are generalized
eigenvectors of {lit}`T`. -/
theorem coe_mem_maxGenEigenspace_restrict {W : Submodule F V} (T : V →ₗ[F] V)
    (hW : ∀ x ∈ W, T x ∈ W) (γ : F) {x : W}
    (hx : x ∈ maxGenEigenspace (T.restrict hW) γ) :
    (x : V) ∈ maxGenEigenspace T γ := by
  rw [mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  have hcoe : ∀ (j : ℕ) (y : W), (((T.restrict hW - γ • 1) ^ j) y : V) =
      ((T - γ • (1 : Module.End F V)) ^ j) (y : V) := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  rw [← hcoe, hk, Submodule.coe_zero]

/-! 8.9 A basis of generalized eigenvectors. -/

/-- {lit}`V` has a basis consisting of generalized eigenvectors of {lit}`T`. -/
def HasGenEigenvectorBasis (T : V →ₗ[F] V) : Prop :=
  ∃ (n : ℕ) (v : Fin n → V) (_ : IsBasis F v),
    ∀ k, ∃ γ : F, IsGeneralizedEigenvector T γ (v k)

/-- A bundled basis indexed by a finite type, listed as {lit}`v₁, …, vₙ`. -/
theorem isBasis_comp_equivFin {ι : Type*} [Fintype ι] (b : Module.Basis ι F V) :
    IsBasis F (b ∘ (Fintype.equivFin ι).symm) :=
  ⟨b.linearIndependent.comp _ (Fintype.equivFin ι).symm.injective, by
    rw [LADR.Section_2A.Spans, Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
      b.span_eq]⟩

/-- Axler's induction for 8.9, in bundled form. -/
@[avoiding Module.End.iSup_maxGenEigenspace_eq_top]
theorem exists_basis_maxGenEigenspace (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) (hn : finrank ℂ V = n) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V),
      ∀ i, ∃ γ : ℂ, b i ∈ maxGenEigenspace T γ := by
  induction n using Nat.strong_induction_on generalizing V with
  | _ n IH =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hn
      exact ⟨Empty, inferInstance, Module.Basis.empty V, fun i => i.elim⟩
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ hpos)
      -- Let {lit}`λ` be an eigenvalue of {lit}`T` (this is where {lit}`F = ℂ` is used).
      obtain ⟨γ, hγ⟩ := LADR.Section_5B.exists_eigenvalue T
      set S := T - γ • (1 : Module.End ℂ V) with hS
      set U := ker (S ^ finrank ℂ V) with hU
      set W := range (S ^ finrank ℂ V) with hW
      -- 8.4 applied to {lit}`T − λI`.
      have hc : IsCompl U W := isCompl_ker_range_pow_finrank S
      -- {lit}`range (T − λI)ⁿ` is invariant under {lit}`T` (5.18).
      have hcomm : Commute T (S ^ finrank ℂ V) :=
        (((Commute.refl T).sub_right ((Commute.one_right T).smul_right γ))).pow_right _
      have hWinv : ∀ x ∈ W, T x ∈ W := by
        rintro _ ⟨u, rfl⟩
        exact ⟨T u, by rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply]⟩
      -- {lit}`null (T − λI)ⁿ ≠ {0}` because {lit}`λ` is an eigenvalue, so
      -- {lit}`dim range (T − λI)ⁿ < n`.
      obtain ⟨v, hv⟩ := hγ.exists_hasEigenvector
      have hvU : v ∈ U := by
        rw [hU, LinearMap.mem_ker]
        have h1 : S v = 0 := by
          rw [hS, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            hv.apply_eq_smul, sub_self]
        have : v ∈ ker (S ^ 1) := by rw [pow_one]; exact h1
        exact ker_pow_le_ker_pow_finrank S 1 this
      have hUpos : 0 < finrank ℂ U :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hvU⟩, fun h => hv.2 (congrArg Subtype.val h)⟩
      have hdim := Submodule.finrank_add_eq_of_isCompl hc
      have hWlt : finrank ℂ W < n := by omega
      -- The induction hypothesis applied to {lit}`T|_{range (T − λI)ⁿ}`.
      obtain ⟨ιW, _, bW, hbW⟩ := IH _ hWlt (T.restrict hWinv) rfl
      let bU := Module.finBasis ℂ U
      refine ⟨Fin (finrank ℂ U) ⊕ ιW, inferInstance,
        (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hc), ?_⟩
      rintro (i | j)
      · refine ⟨γ, ?_⟩
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.coe_inl, Submodule.coe_prodEquivOfIsCompl',
          ZeroMemClass.coe_zero, add_zero]
        rw [mem_maxGenEigenspace]
        exact ⟨finrank ℂ V, (bU i).2⟩
      · obtain ⟨μ, hμ⟩ := hbW j
        refine ⟨μ, ?_⟩
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.coe_inr, Submodule.coe_prodEquivOfIsCompl',
          ZeroMemClass.coe_zero, zero_add]
        exact coe_mem_maxGenEigenspace_restrict T hWinv μ hμ

/-- 8.9 If {lit}`F = ℂ` then {lit}`V` has a basis of generalized eigenvectors of
{lit}`T`. Axler's induction on {lit}`dim V` splits
{lit}`V = null(T − λI)ⁿ ⊕ range(T − λI)ⁿ` by 8.4 and applies the induction
hypothesis to {lit}`T` restricted to the range. -/
theorem hasGenEigenvectorBasis {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : HasGenEigenvectorBasis T := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis_maxGenEigenspace _ T rfl
  refine ⟨_, _, isBasis_comp_equivFin b, fun k => ?_⟩
  obtain ⟨γ, hγ⟩ := hb ((Fintype.equivFin ι).symm k)
  exact ⟨γ, b.ne_zero _, hγ⟩

/-! 8.10 Example: for {lit}`T(z₁, z₂, z₃) = (4z₂, 0, 5z₃)` on {lit}`ℂ³` each
standard basis vector is a generalized eigenvector (for {lit}`0`, {lit}`0` and
{lit}`5`), witnessing 8.9. The generalized eigenspaces themselves are computed
in 8.21. -/

example : IsGeneralizedEigenvector (T_8_6 ℂ) 0 ![1, 0, 0] := by
  refine ⟨?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · rw [mem_maxGenEigenspace]
    refine ⟨3, ?_⟩
    rw [zero_smul, sub_zero, T_8_6_pow_three]
    funext i; fin_cases i <;> simp

example : IsGeneralizedEigenvector (T_8_6 ℂ) 0 ![0, 1, 0] := by
  refine ⟨?_, ?_⟩
  · intro h; have := congrFun h 1; simp at this
  · rw [mem_maxGenEigenspace]
    refine ⟨3, ?_⟩
    rw [zero_smul, sub_zero, T_8_6_pow_three]
    funext i; fin_cases i <;> simp

example : IsGeneralizedEigenvector (T_8_6 ℂ) 5 ![0, 0, 1] := by
  refine ⟨?_, ?_⟩
  · intro h; have := congrFun h 2; simp at this
  · rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;>
      simp [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        T_8_6]

/-! 8.11 A generalized eigenvector corresponds to a unique eigenvalue.

Axler's proof: let {lit}`m` be least with {lit}`(T − αI)ᵐv = 0`. Expanding
{lit}`0 = (T − λI)ⁿv = ((T − αI) + (α − λ)I)ⁿv` binomially and applying
{lit}`(T − αI)ᵐ⁻¹` leaves {lit}`0 = (α − λ)ⁿ(T − αI)ᵐ⁻¹v`. -/

@[avoiding Module.End.disjoint_genEigenspace]
theorem generalizedEigenvector_unique_eigenvalue [Finite F V] (T : V →ₗ[F] V)
    {α γ : F} {v : V} (hα : IsGeneralizedEigenvector T α v)
    (hγ : IsGeneralizedEigenvector T γ v) : α = γ := by
  classical
  obtain ⟨hv, hαmem⟩ := hα
  set A := T - α • (1 : Module.End F V) with hA
  have hex : ∃ k, (A ^ k) v = 0 := (mem_maxGenEigenspace T α v).mp hαmem
  set m := Nat.find hex with hm
  have hmv : (A ^ m) v = 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero, Module.End.one_apply] at hmv
    exact hv hmv
  have hw : (A ^ (m - 1)) v ≠ 0 := Nat.find_min hex (by omega)
  set n := finrank F V
  have h0 : ((T - γ • (1 : Module.End F V)) ^ n) v = 0 :=
    (mem_maxGenEigenspace_iff_pow_finrank T γ v).mp hγ.2
  set y := algebraMap F (Module.End F V) (α - γ) with hy
  have hsplit : T - γ • (1 : Module.End F V) = A + y := by
    rw [hA, hy, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
  have hcomm : Commute A y := (Algebra.commutes _ _).symm
  rw [hsplit, hcomm.add_pow, LinearMap.sum_apply] at h0
  -- Each term is a scalar multiple of {lit}`(T − αI)ᵏ v`.
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (A ^ k * y ^ (n - k) * (n.choose k : Module.End F V)) v =
        ((α - γ) ^ (n - k) * n.choose k) • (A ^ k) v := by
    intro k _
    rw [mul_assoc, show y ^ (n - k) * (n.choose k : Module.End F V) =
      algebraMap F (Module.End F V) ((α - γ) ^ (n - k) * n.choose k) by
        rw [map_mul, map_pow, map_natCast], Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul]
  rw [Finset.sum_congr rfl hterm] at h0
  -- Apply {lit}`(T − αI)ᵐ⁻¹`: only the {lit}`k = 0` term survives.
  have h1 := congrArg (A ^ (m - 1)) h0
  rw [map_zero, map_sum, Finset.sum_eq_single 0] at h1
  · rw [map_smul, pow_zero, Module.End.one_apply, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at h1
    have hpow : (α - γ) ^ n = 0 := (smul_eq_zero.mp h1).resolve_right hw
    have hn0 : n ≠ 0 := by rintro h; rw [h, pow_zero] at hpow; exact one_ne_zero hpow
    exact sub_eq_zero.mp ((pow_eq_zero_iff hn0).mp hpow)
  · intro k _ hk
    rw [map_smul, ← Module.End.mul_apply, ← pow_add,
      show m - 1 + k = (m - 1 + k - m) + m by omega, pow_add, Module.End.mul_apply, hmv,
      map_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-! 8.12 Generalized eigenvectors corresponding to distinct eigenvalues are
linearly independent.

Axler argues from a shortest dependent list {lit}`v₁, …, vₘ`; we run the same
argument as an induction on {lit}`m`. Applying {lit}`(T − λₘI)ⁿ` to
{lit}`a₁v₁ + ⋯ + aₘvₘ = 0` kills {lit}`vₘ` (8.13), and each
{lit}`(T − λₘI)ⁿvₖ` ({lit}`k < m`) is a generalized eigenvector for {lit}`λₖ`
(nonzero by 8.11). -/

@[avoiding Module.End.independent_genEigenspace, Module.End.eigenvectors_linearIndependent]
theorem generalizedEigenvectors_linearIndependent [Finite F V] (T : V →ₗ[F] V) {m : ℕ}
    (γ : Fin m → F) (hγ : Function.Injective γ) (v : Fin m → V)
    (hv : ∀ k, IsGeneralizedEigenvector T (γ k) (v k)) :
    LinearIndependent F v := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    set n := finrank F V
    have hc : ∀ a b : F, Commute (T - a • (1 : Module.End F V)) (T - b • 1) := by
      intro a b
      exact ((Commute.refl T).sub_right ((Commute.one_right T).smul_right b)).sub_left
        (((Commute.one_left T).smul_left a).sub_right
          (((Commute.one_left _).smul_left a).smul_right b))
    set P := (T - γ (Fin.last m) • (1 : Module.End F V)) ^ n with hP
    have hPlast : P (v (Fin.last m)) = 0 :=
      (mem_maxGenEigenspace_iff_pow_finrank T _ _).mp (hv _).2
    -- the {lit}`(T − λₘI)ⁿ vₖ` are generalized eigenvectors for {lit}`λₖ`
    have hw : ∀ i : Fin m, IsGeneralizedEigenvector T ((γ ∘ Fin.castSucc) i)
        ((P ∘ v ∘ Fin.castSucc) i) := by
      intro i
      refine ⟨fun h0 => ?_, ?_⟩
      · have := generalizedEigenvector_unique_eigenvalue T (hv i.castSucc)
          ⟨(hv i.castSucc).1, (mem_maxGenEigenspace_iff_pow_finrank T _ _).mpr h0⟩
        exact (Fin.castSucc_lt_last i).ne (hγ this)
      · rw [mem_maxGenEigenspace_iff_pow_finrank]
        simp only [Function.comp_apply]
        rw [← Module.End.mul_apply, ((hc _ _).pow_pow n n).eq, Module.End.mul_apply,
          (mem_maxGenEigenspace_iff_pow_finrank T _ _).mp (hv _).2, map_zero]
    have hli := ih (γ ∘ Fin.castSucc) (hγ.comp (Fin.castSucc_injective m)) _ hw
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h1 : ∑ i : Fin m, a i.castSucc • (P ∘ v ∘ Fin.castSucc) i = 0 := by
      have := congrArg P ha
      rw [map_sum, map_zero, Fin.sum_univ_castSucc, map_smul, hPlast, smul_zero,
        add_zero] at this
      simpa only [map_smul, Function.comp_apply] using this
    have ha' : ∀ i : Fin m, a i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hli _ h1
    intro i
    refine Fin.lastCases ?_ (fun i => ha' i) i
    rw [Fin.sum_univ_castSucc] at ha
    simp only [ha', zero_smul, Finset.sum_const_zero, zero_add] at ha
    exact (smul_eq_zero.mp ha).resolve_right (hv _).1

/-! # Nilpotent Operators -/

/-! 8.14 Definition: nilpotent — some power is {lit}`0`; mathlib's
{name}`IsNilpotent`. -/

theorem isNilpotent_iff_exists_pow (T : V →ₗ[F] V) :
    IsNilpotent T ↔ ∃ k : ℕ, T ^ k = 0 := Iff.rfl

/-! 8.15 Example: nilpotent operators.

(a) {lit}`T(z₁, z₂, z₃, z₄) = (0, 0, z₁, z₂)` on {lit}`F⁴`, since {lit}`T² = 0`.
(b) The operator on {lit}`F³` with matrix
{lit}`[[-3, 9, 0], [-7, 9, 6], [4, 0, -6]]`, whose cube is {lit}`0`.
(c) Differentiation on {lit}`𝒫ₘ(ℝ)`, since {lit}`D^{m+1} = 0`. -/

def T_8_15a (F : Type*) [Field F] : (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun v := ![0, 0, v 0, v 1]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

example : IsNilpotent (T_8_15a F) := by
  refine ⟨2, ?_⟩
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;>
    simp [pow_succ, Module.End.mul_apply, T_8_15a]

/-- The matrix of 8.15(b). -/
def A_8_15b (F : Type*) [Field F] : Matrix (Fin 3) (Fin 3) F :=
  !![-3, 9, 0; -7, 9, 6; 4, 0, -6]

/-- 8.15(b) The cube of the matrix of 8.15(b) is the zero matrix. -/
theorem A_8_15b_pow_three : (A_8_15b F) ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A_8_15b, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- 8.15(b) The operator on {lit}`F³` with that matrix is therefore nilpotent. -/
theorem isNilpotent_toLin'_A_8_15b : IsNilpotent (Matrix.toLinAlgEquiv' (A_8_15b F)) :=
  ⟨3, by rw [← map_pow, A_8_15b_pow_three, map_zero]⟩

/-- 8.15(c) Differentiation on {lit}`𝒫ₘ(ℝ)` (modelled as
{lit}`Polynomial.degreeLT ℝ (m+1)`) is nilpotent: {lit}`D^{m+1} = 0`. -/
theorem isNilpotent_derivative_degreeLT (m : ℕ)
    (D : Polynomial.degreeLT ℝ (m + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (m + 1))
    (hD : ∀ p : Polynomial.degreeLT ℝ (m + 1),
      (D p : Polynomial ℝ) = Polynomial.derivative (p : Polynomial ℝ)) :
    IsNilpotent D := by
  have hpow : ∀ (k : ℕ) (p : Polynomial.degreeLT ℝ (m + 1)),
      ((D ^ k) p : Polynomial ℝ) = Polynomial.derivative^[k] (p : Polynomial ℝ) := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [pow_succ, Module.End.mul_apply, ih (D p), hD p, ← Function.iterate_succ_apply]
  refine ⟨m + 1, ?_⟩
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [hpow]
  have hdeg : (p : Polynomial ℝ).natDegree < m + 1 := by
    rcases eq_or_ne (p : Polynomial ℝ) 0 with h0 | h0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp p.2)
  rw [Polynomial.iterate_derivative_eq_zero hdeg]
  rfl

/-! 8.16 If {lit}`T` is nilpotent then {lit}`T^{dim V} = 0`: from
{lit}`null Tᵏ = V`, 8.1 and 8.3 give {lit}`null T^{dim V} = V`. -/

@[avoiding Module.End.ker_pow_le_ker_pow_finrank]
theorem pow_finrank_eq_zero_of_isNilpotent [Finite F V] (T : V →ₗ[F] V)
    (h : IsNilpotent T) : T ^ finrank F V = 0 := by
  obtain ⟨k, hk⟩ := h
  have hker : ker (T ^ k) = ⊤ := by rw [hk]; exact LinearMap.ker_zero
  have hle := ker_pow_le_ker_pow_finrank T k
  rw [hker, top_le_iff] at hle
  exact LinearMap.ker_eq_top.mp hle

/-! Remark after 8.14: {lit}`T` is nilpotent iff every nonzero vector is a
generalized eigenvector for {lit}`0`, i.e. iff {lit}`G(0, T) = V`. -/

theorem maxGenEigenspace_zero_eq_ker_pow [Finite F V] (T : V →ₗ[F] V) :
    maxGenEigenspace T 0 = ker (T ^ finrank F V) := by
  ext v
  rw [mem_maxGenEigenspace_iff_pow_finrank, zero_smul, sub_zero, LinearMap.mem_ker]

theorem isNilpotent_iff_maxGenEigenspace_zero_eq_top [Finite F V] (T : V →ₗ[F] V) :
    IsNilpotent T ↔ maxGenEigenspace T 0 = ⊤ := by
  rw [maxGenEigenspace_zero_eq_ker_pow, LinearMap.ker_eq_top]
  exact ⟨fun h => pow_finrank_eq_zero_of_isNilpotent T h, fun h => ⟨finrank F V, h⟩⟩

/-! 8.17 Eigenvalues of a nilpotent operator.

(a) If {lit}`T` is nilpotent then {lit}`0` is an eigenvalue of {lit}`T` and
{lit}`T` has no other eigenvalues. (b) If {lit}`F = ℂ` and {lit}`0` is the only
eigenvalue of {lit}`T`, then {lit}`T` is nilpotent. -/

theorem zero_hasEigenvalue_of_isNilpotent [Finite F V] [Nontrivial V]
    (T : V →ₗ[F] V) (h : IsNilpotent T) : HasEigenvalue T 0 := by
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hne : ∀ k, (T ^ k) v ≠ 0 := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact fun hh => ih (hinj (hh.trans (map_zero T).symm))
    exact hne (finrank F V)
      (by rw [pow_finrank_eq_zero_of_isNilpotent T h, LinearMap.zero_apply])
  have htfae := (tfae_isEigenvalue T 0).out 1 2
  rw [htfae]
  simpa using hnotinj

theorem eigenvalue_eq_zero_of_isNilpotent (T : V →ₗ[F] V) (h : IsNilpotent T)
    {γ : F} (hγ : HasEigenvalue T γ) : γ = 0 := by
  obtain ⟨v, hv, hTv⟩ := Module.End.hasEigenvalue_iff_exists.mp hγ
  obtain ⟨k, hk⟩ := h
  have h1 : ∀ n, (T ^ n) v = γ ^ n • v := by
    intro n
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTv, smul_smul, pow_succ]
  have hpow : (γ ^ k) • v = 0 := by rw [← h1, hk, LinearMap.zero_apply]
  have hlk : γ ^ k = 0 := (smul_eq_zero.mp hpow).resolve_right hv
  have hk0 : k ≠ 0 := by rintro rfl; simp at hlk
  exact pow_eq_zero_iff hk0 |>.mp hlk

theorem isNilpotent_of_zero_only_eigenvalue {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Finite ℂ V] (T : V →ₗ[ℂ] V)
    (h : ∀ γ : ℂ, HasEigenvalue T γ → γ = 0) : IsNilpotent T := by
  obtain ⟨hprod, hroots⟩ := minpoly_eq_prod_roots T
  have hall : ∀ a ∈ (minpoly ℂ T).roots, a = 0 := fun a ha => h a ((hroots a).mp ha)
  have hmap : Multiset.map (fun a => Polynomial.X - Polynomial.C a) (minpoly ℂ T).roots
      = Multiset.replicate (minpoly ℂ T).roots.card Polynomial.X := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map], ?_⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    rw [hall a ha, map_zero, sub_zero]
  have hmin : minpoly ℂ T = Polynomial.X ^ (minpoly ℂ T).roots.card := by
    conv_lhs => rw [hprod, hmap, Multiset.prod_replicate]
  have haeval := minpoly.aeval ℂ T
  rw [hmin, map_pow, Polynomial.aeval_X] at haeval
  exact ⟨_, haeval⟩

/-! 8.18 Minimal polynomial and upper-triangular matrix of a nilpotent operator.

The following are equivalent: (a) {lit}`T` is nilpotent; (b) the minimal
polynomial of {lit}`T` is {lit}`zᵐ` for some positive integer {lit}`m`; (c) there
is a basis with respect to which the matrix of {lit}`T` is upper triangular with
{lit}`0` on the diagonal. Axler: (a) ⟹ (b) by 5.29; (b) ⟹ (c) by 5.27(a), 5.44
and 5.41; (c) ⟹ (a) by 5.40. -/

theorem tfae_isNilpotent [Finite F V] [Nontrivial V] (T : V →ₗ[F] V) :
    [IsNilpotent T,
      ∃ m : ℕ, 0 < m ∧ minpoly F T = Polynomial.X ^ m,
      ∃ (n : ℕ) (v : Fin n → V) (hv : IsBasis F v),
        IsUpperTriangular (matrixOf hv hv T) ∧ ∀ k, matrixOf hv hv T k k = 0].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨k, hk⟩
    have hdvd : minpoly F T ∣ Polynomial.X ^ k := by
      rw [← aeval_eq_zero_iff_minpoly_dvd, map_pow, Polynomial.aeval_X]; exact hk
    obtain ⟨i, _, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X k).mp hdvd
    have hmonicX : (Polynomial.X ^ i : Polynomial F).Monic := Polynomial.monic_X.pow i
    have heq : minpoly F T = Polynomial.X ^ i :=
      Polynomial.eq_of_monic_of_associated
        (minpoly.monic (Algebra.IsIntegral.isIntegral T)) hmonicX hassoc
    refine ⟨i, ?_, heq⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exfalso
      rw [pow_zero] at heq
      have haeval := minpoly.aeval F T
      rw [heq, map_one] at haeval
      exact one_ne_zero haeval
    · exact hpos
  tfae_have 2 → 3 := by
    rintro ⟨m, hm, hminpoly⟩
    have hprod : minpoly F T = ∏ _k : Fin m, (Polynomial.X - Polynomial.C (0 : F)) := by
      rw [hminpoly]
      simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨n, v, hv, hA⟩ :=
      (exists_upperTriangular_iff_minpoly_eq_prod T).mpr ⟨m, fun _ => 0, hprod⟩
    refine ⟨n, v, hv, hA, fun k => ?_⟩
    have heig : HasEigenvalue T (matrixOf hv hv T k k) :=
      (isEigenvalue_iff_diag hv T hA _).mpr ⟨k, rfl⟩
    have hroot := (isEigenvalue_iff_isRoot T _).mp heig
    rw [hminpoly, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X] at hroot
    exact (pow_eq_zero_iff (by omega : m ≠ 0)).mp hroot
  tfae_have 3 → 1 := by
    rintro ⟨n, v, hv, hA, hdiag⟩
    have h := aeval_prod_diag_eq_zero hv T hA
    simp only [hdiag, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_pow, Polynomial.aeval_X] at h
    exact ⟨n, h⟩
  tfae_finish

/-- 8.18 (a) ⟺ (b). -/
theorem isNilpotent_iff_minpoly_eq_X_pow [Finite F V] [Nontrivial V] (T : V →ₗ[F] V) :
    IsNilpotent T ↔ ∃ m : ℕ, 0 < m ∧ minpoly F T = Polynomial.X ^ m :=
  (tfae_isNilpotent T).out 1 2

/-- 8.18 (a) ⟹ (c). -/
theorem exists_strictUpperTriangular_of_nilpotent [Finite F V] [Nontrivial V]
    (T : V →ₗ[F] V) (hT : IsNilpotent T) :
    ∃ (n : ℕ) (v : Fin n → V) (hv : IsBasis F v),
      IsUpperTriangular (matrixOf hv hv T) ∧ ∀ k, matrixOf hv hv T k k = 0 :=
  ((tfae_isNilpotent T).out 1 3).mp hT

/-! # Exercises -/

/-- 8A.1 -/
theorem exercise_8A_1 [Finite F V] (T : V →ₗ[F] V)
    (h4 : finrank F (ker (T ^ 4)) = 8) (h6 : finrank F (ker (T ^ 6)) = 9)
    (m : ℕ) (hm : 5 ≤ m) : finrank F (ker (T ^ m)) = 9 := by
  -- observe ker T^5, since bigger than ker T^4 but smaller than T^6,
  -- it's dimensions can only be 8 or 9
  -- but if 8, by theorem ker T^6 would also be 8, which contradicts h6.
  have h45 := ker_pow_mono T (show 4 ≤ 5 by omega)
  have h56 := ker_pow_mono T (show 5 ≤ 6 by omega)
  have d45 := Submodule.finrank_mono h45
  have d56 := Submodule.finrank_mono h56
  have h5 : finrank F (ker (T ^ 5)) = 9 := by
    by_contra hne
    have heq : ker (T ^ 4) = ker (T ^ 5) :=
      Submodule.eq_of_le_of_finrank_eq h45 (by omega)
    have h46 : ker (T ^ (4 + 2)) = ker (T ^ 4) := ker_pow_stabilizes T heq 2
    rw [show 4 + 2 = 6 from rfl] at h46
    rw [h46] at h6
    omega
  -- so ker T^5 = ker T^6, and by 8.2 every later null space equals ker T^5
  have heq : ker (T ^ 5) = ker (T ^ 6) :=
    Submodule.eq_of_le_of_finrank_eq h56 (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [ker_pow_stabilizes T heq k, h5]

/-- 8A.2 -/
theorem exercise_8A_2 (T : V →ₗ[F] V) {m : ℕ} (hm : 0 < m) (v : V)
    (h1 : (T ^ (m - 1)) v ≠ 0) (h2 : (T ^ m) v = 0) :
    LinearIndependent F (fun k : Fin m => (T ^ (k : ℕ)) v) := by
  -- assume we have ∑i < m, ai * (T ^ i) v = 0
  -- multiply by T^(m-1) both sides, on the left all terms except a0 v go to zero
  -- so a0 v = 0, which implies a0 = 0 since v ≠ 0 under T^(m-1)
  -- then multiply by T^(m-2), the next term a1 * T^(m-1) v survives, all others go to zero
  -- so a1 = 0, repleat this process to get that all ai = 0, hence the family is linearly independent.
  rw [Fintype.linearIndependent_iff]
  intro a ha
  suffices key : ∀ n, ∀ i : Fin m, (i : ℕ) = n → a i = 0 from fun i => key i i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have h := congrArg (T ^ (m - 1 - n)) ha
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_smul, ← Module.End.mul_apply, ← pow_add,
        show m - 1 - n + i = m - 1 by omega] at h
      exact (smul_eq_zero.mp h).resolve_right h1
    · intro j _ hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · rw [ih j (by omega) j rfl, zero_smul, map_zero]
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add,
          show m - 1 - n + j = (m - 1 - n + j - m) + m by omega, pow_add,
          Module.End.mul_apply, h2, map_zero, smul_zero]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'

/-- 8A.3 -/
theorem exercise_8A_3 [Finite F V] (T : V →ₗ[F] V) :
    IsCompl (ker T) (range T) ↔ ker (T ^ 2) = ker T := by
  -- LHS can be replaces with ker T ∩ range T = {0} (since dimension give the union is V if the sum is direct)
  -- RHS, can be replaced with ker T^2 ⊆ ker T (since the other direction is always true)
  -- => assume v in ker T^2, so T^2 v = 0, say w = T v, thus w ∈ range T
  --    and T w = 0, so w ∈ ker T ∩ range T, which is {0} under LHS assumption
  --    hence w = 0, so T v = w = 0, which implies v ∈ ker T, proving RHS.
  -- <= assume v ∈ ker T and range T, so exists w such that v = T w
  --    then T v = T (T w) = T^2 w = 0, by assumption this implies w ∈ ker T too
  --    hence v = T w = 0, so v ∈ ker T ∩ range T, which is {0} under LHS assumption, proving LHS.
  have hL : IsCompl (ker T) (range T) ↔ Disjoint (ker T) (range T) :=
    ⟨fun h => h.disjoint, fun h => ⟨h, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _
      (LADR.Section_3B.finrank_ker_add_finrank_range T).ge h)⟩⟩
  have hR : ker (T ^ 2) = ker T ↔ ker (T ^ 2) ≤ ker T :=
    ⟨fun h => h.le, fun h => le_antisymm h (by simpa using ker_pow_mono T (show 1 ≤ 2 by omega))⟩
  rw [hL, hR, Submodule.disjoint_def]
  constructor
  · intro h v hv
    set w := T v with hw
    have hwr : w ∈ range T := ⟨v, rfl⟩
    have hwk : w ∈ ker T := by
      rw [LinearMap.mem_ker, hw, ← Module.End.mul_apply, ← sq]
      exact LinearMap.mem_ker.mp hv
    exact LinearMap.mem_ker.mpr (h w hwk hwr)
  · rintro h v hvk ⟨w, rfl⟩
    have hw : w ∈ ker (T ^ 2) := by
      rw [LinearMap.mem_ker, sq, Module.End.mul_apply]
      exact LinearMap.mem_ker.mp hvk
    exact LinearMap.mem_ker.mp (h hw)

/-- 8A.4 -/
theorem exercise_8A_4 [Finite F V] (T : V →ₗ[F] V) (γ : F) (m : ℕ) (hm : 0 < m)
    (h : (Polynomial.X - Polynomial.C γ) ^ m ∣ minpoly F T) :
    m ≤ finrank F (ker ((T - γ • (1 : Module.End F V)) ^ m)) := by
  -- min poly = (z - γ)ᵐ p(z) for some p(z)
  set S := T - γ • (1 : Module.End F V) with hS_def
  have hS : aeval T (Polynomial.X - Polynomial.C γ) = S := by
    simp [hS_def, Algebra.algebraMap_eq_smul_one]
  obtain ⟨p, hp⟩ := h
  -- first there exists a v ∈ V, s.t. (T - γI)^(m-1) p(T)v ≠ 0, otherwise
  -- (z - γ)^(m-1) p(z) would be a smaller annihilating polynomial.
  set q := (Polynomial.X - Polynomial.C γ) ^ (m - 1) * p with hq_def
  have hpq : minpoly F T = (Polynomial.X - Polynomial.C γ) * q := by
    rw [hp, hq_def, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  have hqmon : q.Monic := by
    refine (Polynomial.monic_X_sub_C γ).of_mul_monic_left ?_
    rw [← hpq]; exact minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hq : aeval T q ≠ 0 := by
    intro hq0
    have hdeg := Polynomial.natDegree_le_natDegree (minpoly.min F T hqmon hq0)
    rw [hpq, (Polynomial.monic_X_sub_C γ).natDegree_mul hqmon,
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hq
  -- let w = p(T)v, (T - γI)ᵐ w = 0, but (T - γI)^(m-1) w ≠ 0 otherwise we will have a smaller min poly.
  set w := aeval T p v with hw
  have h1 : (S ^ (m - 1)) w ≠ 0 := by
    rw [hq_def, map_mul, map_pow, hS, Module.End.mul_apply] at hv
    exact hv
  have h2 : (S ^ m) w = 0 := by
    have := minpoly.aeval F T
    rw [hp, map_mul, map_pow, hS] at this
    rw [hw, ← Module.End.mul_apply, this, LinearMap.zero_apply]
  -- by ex2, we have found m linearlly independed vectors
  -- w, (T - γI) w, ..., (T - γI)^(m-1) w that are non-zero
  have hli := exercise_8A_2 S hm w h1 h2
  -- but are all in ker (T - γI)ᵐ, thus the dimension of the kernel is ≥ m.
  have hmem : ∀ k : Fin m, (S ^ (k : ℕ)) w ∈ ker (S ^ m) := by
    intro k
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add,
      Module.End.mul_apply, h2, map_zero]
  have hli' : LinearIndependent F (fun k : Fin m => (⟨_, hmem k⟩ : ker (S ^ m))) :=
    LinearIndependent.of_comp (ker (S ^ m)).subtype hli
  simpa using hli'.fintype_card_le_finrank

/-- 8A.5 -/
theorem exercise_8A_5 [Finite F V] (T : V →ₗ[F] V) (m : ℕ) :
    finrank F (ker (T ^ m)) ≤ m * finrank F (ker T) := by
  -- use ex 21 in 3B that says if T: V -> W, and U is subspace of W
  -- let U' = T⁻¹(U), then dim U' = dim U ∩ range T + dim ker T
  -- as a consequence dim U' ≤ dim U + dim ker T
  -- we will prove by induction on m.
  -- base case is trivial
  -- now apply ex 21 with T as T, and U as ker (T ^ (m-1))
  -- U' = ker (T ^ m)
  -- so dim ker (T ^ m) ≤ dim ker (T ^ (m-1)) + dim ker T
  -- ≤ (m - 1) * dim ker T + dim ker T = m * dim ker T (by induction)
  have step : ∀ U : Submodule F V,
      finrank F (Submodule.comap T U) ≤ finrank F U + finrank F (ker T) := by
    intro U
    rw [LADR.Section_3B.exercise_3B_21_b T U]
    have := Submodule.finrank_mono (inf_le_left : U ⊓ range T ≤ U)
    omega
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    have hcomap : Submodule.comap T (ker (T ^ m)) = ker (T ^ (m + 1)) := by
      ext v
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, pow_succ,
        Module.End.mul_apply]
    have := step (ker (T ^ m))
    rw [hcomap] at this
    rw [add_mul, one_mul]
    omega

/-- 8A.6 -/
theorem exercise_8A_6 (T : V →ₗ[F] V) (k : ℕ) :
    range (T ^ (k + 1)) ≤ range (T ^ k) := by
  -- let v in range (T ^ (k + 1)),
  -- so exists w, s.t. v = T ^ (k + 1) w
  -- then v = (T ^ k (Tw)), so v ∈ range (T ^ k)
  rintro v ⟨w, rfl⟩
  exact ⟨T w, by rw [pow_succ, Module.End.mul_apply]⟩

/-- 8A.7 -/
theorem exercise_8A_7 (T : V →ₗ[F] V) (m : ℕ)
    (h : range (T ^ m) = range (T ^ (m + 1))) (k : ℕ) (hk : m < k) :
    range (T ^ k) = range (T ^ m) := by
  -- key step: for every j ≥ m, range T ^ (j + 1) = range T ^ j
  have key : ∀ j, m ≤ j → range (T ^ (j + 1)) = range (T ^ j) := by
    intro j hj
    --    ⊆ is exercise_8A_6
    refine le_antisymm (exercise_8A_6 T j) ?_
    --    ⊇ assume v ∈ range T ^ j, so v = T ^ j w for some w
    rintro v ⟨w, rfl⟩
    --      v = T ^ (j - m) (T ^ m w)
    --      but T ^ m w ∈ range (T ^ m) = range (T ^ (m + 1))
    have hw : (T ^ m) w ∈ range (T ^ (m + 1)) := by rw [← h]; exact ⟨w, rfl⟩
    --      so exists u with T ^ m w = T ^ (m + 1) u
    obtain ⟨u, hu⟩ := hw
    --      v = T ^ (j - m) (T ^ (m + 1) u) = T ^ (j + 1) u, so v ∈ range T ^ (j + 1)
    refine ⟨u, ?_⟩
    rw [show j + 1 = (j - m) + (m + 1) by omega, pow_add, Module.End.mul_apply, hu,
      ← Module.End.mul_apply, ← pow_add, show j - m + m = j by omega]
  -- then induction on k - m: range T ^ k = range T ^ (k - 1) = ... = range T ^ m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  clear hk
  induction d with
  | zero => exact key m le_rfl
  | succ d ih =>
    rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, key _ (by omega), ih]

/-- 8A.8 -/
theorem exercise_8A_8 [Finite F V] (T : V →ₗ[F] V) (k : ℕ) :
    range (T ^ (finrank F V + k)) = range (T ^ finrank F V) := by
  -- using 6 and 7, at each step either the rank stabilize or
  -- drops by at least 1 dim.
  -- the number of drop can be at most finrank F V
  -- because eventually we get to at least {0}, and the rank has to stabilize after n steps.
  set n := finrank F V with hn
  have stab : ∀ j, range (T ^ j) = range (T ^ (j + 1)) →
      ∀ i, j ≤ i → range (T ^ i) = range (T ^ j) := by
    intro j hj i hi
    rcases hi.lt_or_eq with hlt | rfl
    · exact exercise_8A_7 T j hj i hlt
    · rfl
  obtain ⟨j, hjn, hj⟩ : ∃ j ≤ n, range (T ^ j) = range (T ^ (j + 1)) := by
    by_contra hne
    push Not at hne
    have hdim : ∀ j ≤ n + 1, j + finrank F (range (T ^ j)) ≤ n := by
      intro j
      induction j with
      | zero => intro _; have := Submodule.finrank_le (range (T ^ 0)); omega
      | succ j ih =>
        intro hj
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (exercise_8A_6 T j) fun he => hne j (by omega) he.symm)
        have := ih (by omega)
        omega
    have := hdim (n + 1) le_rfl
    omega
  rw [stab j hj _ (by omega), stab j hj _ hjn]

/-- 8A.9 -/
theorem exercise_8A_9 [Finite F V] (T : V →ₗ[F] V) (m : ℕ) :
    ker (T ^ m) = ker (T ^ (m + 1)) ↔ range (T ^ m) = range (T ^ (m + 1)) := by
  -- use rank-nullity theorem.
  -- => dim range T ^ (m + 1) = dim V - dim ker T ^ (m + 1) =
  --    = dim V - dim ker T ^ m = dim range T ^ m
  --    but we know range T ^ (m + 1) ≤ range T ^ m, so equality must hold.
  -- <= same argument in reverse
  have h1 := LADR.Section_3B.finrank_ker_add_finrank_range (T ^ m)
  have h2 := LADR.Section_3B.finrank_ker_add_finrank_range (T ^ (m + 1))
  constructor
  · intro hk
    have hd : finrank F (range (T ^ (m + 1))) = finrank F (range (T ^ m)) := by
      rw [hk] at h1; omega
    exact (Submodule.eq_of_le_of_finrank_eq (exercise_8A_6 T m) hd).symm
  · intro hr
    have hd : finrank F (ker (T ^ m)) = finrank F (ker (T ^ (m + 1))) := by
      rw [hr] at h1; omega
    exact Submodule.eq_of_le_of_finrank_eq (ker_pow_le_ker_pow_succ T m) hd

/-- 8A.10 {lit}`T(w, z) = (z, 0)` on {lit}`ℂ²`: find all generalized
eigenvectors. -/
-- eigenvalues - T(w,z) = (z, 0) = λ(w,z), gives z = λ w and 0 = λ z
-- either λ = 0, in which case z = 0 and w arbitrary.
-- or λ ≠ 0, in which case w = 0 and z = 0, giving the zero vector, which is not an eigenvector.
-- so 0 is the only eigenvalue.
-- T^2 = 0, so every vector is a generalized eigenvector for λ = 0.
def T_ex_8A_10 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The set of generalized eigenvectors of {lit}`T_ex_8A_10` — to be
determined. -/
def genEigenvectors_8A_10 : Set (Fin 2 → ℂ) := {v | v ≠ 0}

theorem exercise_8A_10 (v : Fin 2 → ℂ) :
    (∃ γ : ℂ, IsGeneralizedEigenvector T_ex_8A_10 γ v) ↔
      v ∈ genEigenvectors_8A_10 := by
  simp only [isGeneralizedEigenvector_iff_exists_pow, genEigenvectors_8A_10, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hv, _⟩
    exact hv
  · intro hv
    -- T^2 = 0, so every vector is a generalized eigenvector for λ = 0.
    refine ⟨0, hv, 2, by norm_num, ?_⟩
    rw [zero_smul, sub_zero, sq, Module.End.mul_apply]
    funext i
    fin_cases i <;> simp [T_ex_8A_10]

/-- A monic polynomial that splits is a product {lit}`(z − γ₁)⋯(z − γₘ)`. -/
theorem exists_eq_prod_X_sub_C_of_splits {p : Polynomial F} (hmon : p.Monic)
    (hs : p.Splits) :
    ∃ (m : ℕ) (γ : Fin m → F), p = ∏ i, (Polynomial.X - Polynomial.C (γ i)) := by
  have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.splits_iff_card_roots.mp hs)
  rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at h
  set L := p.roots.toList.map (fun a => Polynomial.X - Polynomial.C a) with hL
  refine ⟨L.length, fun i => p.roots.toList[i.1]'(by simpa [hL] using i.2), ?_⟩
  conv_lhs => rw [← h, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
  rw [← Fin.prod_univ_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Axler's induction for 8.9 over any field, assuming the minimal polynomial
is a product of linear factors (used in place of {lit}`F = ℂ` to get an
eigenvalue). -/
theorem exists_basis_maxGenEigenspace_of_minpoly_eq_prod (n : ℕ) {V : Type u}
    [AddCommGroup V] [Module F V] [Finite F V] (T : V →ₗ[F] V)
    (hP : ∃ (m : ℕ) (γ : Fin m → F),
      minpoly F T = ∏ i, (Polynomial.X - Polynomial.C (γ i)))
    (hn : finrank F V = n) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι F V),
      ∀ i, ∃ γ : F, b i ∈ maxGenEigenspace T γ := by
  induction n using Nat.strong_induction_on generalizing V with
  | _ n IH =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hn
      exact ⟨Empty, inferInstance, Module.Basis.empty V, fun i => i.elim⟩
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ hpos)
      obtain ⟨m, γs, hγs⟩ := hP
      -- each γ i is a zero of the minimal polynomial, hence an eigenvalue (5.27);
      -- there is at least one, since the minimal polynomial is not 1.
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact absurd (by simpa using hγs) (minpoly.ne_one F T)
        · exact hm
      set γ := γs ⟨0, hm⟩
      have hγ : HasEigenvalue T γ := by
        rw [isEigenvalue_iff_isRoot, hγs, Polynomial.IsRoot.def, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp [γ])
      set S := T - γ • (1 : Module.End F V) with hS
      set U := ker (S ^ finrank F V) with hU
      set W := range (S ^ finrank F V) with hW
      have hc : IsCompl U W := isCompl_ker_range_pow_finrank S
      have hcomm : Commute T (S ^ finrank F V) :=
        (((Commute.refl T).sub_right ((Commute.one_right T).smul_right γ))).pow_right _
      have hWinv : InvariantUnder T W := by
        rintro _ ⟨u, rfl⟩
        exact ⟨T u, by rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply]⟩
      obtain ⟨v, hv⟩ := hγ.exists_hasEigenvector
      have hvU : v ∈ U := by
        rw [hU, LinearMap.mem_ker]
        have h1 : S v = 0 := by
          rw [hS, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            hv.apply_eq_smul, sub_self]
        have : v ∈ ker (S ^ 1) := by rw [pow_one]; exact h1
        exact ker_pow_le_ker_pow_finrank S 1 this
      have hUpos : 0 < finrank F U :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hvU⟩, fun h => hv.2 (congrArg Subtype.val h)⟩
      have hdim := Submodule.finrank_add_eq_of_isCompl hc
      have hWlt : finrank F W < n := by omega
      -- the minimal polynomial of {lit}`T|_W` divides that of {lit}`T` (5.31),
      -- so it is still a product of linear factors.
      have hPW : ∃ (m : ℕ) (γ : Fin m → F),
          minpoly F (T.restrict hWinv) = ∏ i, (Polynomial.X - Polynomial.C (γ i)) := by
        have hdvd : minpoly F (T.restrict hWinv) ∣ minpoly F T :=
          LADR.Section_5B.minpoly_restrict_dvd T W hWinv
        have hs : (minpoly F T).Splits := by
          rw [hγs]; exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
        exact exists_eq_prod_X_sub_C_of_splits
          (minpoly.monic (Algebra.IsIntegral.isIntegral _))
          (hs.of_dvd (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)) hdvd)
      obtain ⟨ιW, _, bW, hbW⟩ := IH _ hWlt (T.restrict hWinv) hPW rfl
      let bU := Module.finBasis F U
      refine ⟨Fin (finrank F U) ⊕ ιW, inferInstance,
        (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hc), ?_⟩
      rintro (i | j)
      · refine ⟨γ, ?_⟩
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.coe_inl, Submodule.coe_prodEquivOfIsCompl',
          ZeroMemClass.coe_zero, add_zero]
        rw [mem_maxGenEigenspace]
        exact ⟨finrank F V, (bU i).2⟩
      · obtain ⟨μ, hμ⟩ := hbW j
        refine ⟨μ, ?_⟩
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.coe_inr, Submodule.coe_prodEquivOfIsCompl',
          ZeroMemClass.coe_zero, zero_add]
        exact coe_mem_maxGenEigenspace_restrict T hWinv μ hμ

/-- 8A.11 (stated for {lit}`F = ℝ`; the case {lit}`F = ℂ` follows from 5.27(b)
and 8.9). There is a basis of generalized eigenvectors iff the minimal
polynomial is a product of linear factors. -/
theorem exercise_8A_11 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) :
    HasGenEigenvectorBasis T ↔
      ∃ (m : ℕ) (γ : Fin m → ℝ),
        minpoly ℝ T = ∏ i, (Polynomial.X - Polynomial.C (γ i)) := by
  constructor
  -- => take ei as the gen eigenvector basis for V
  · rintro ⟨n, e, he, hγ⟩
    choose γ hγ using hγ
  --    then (T - (λi) I)^k ei = 0 for some k
    -- (k = dim V works for every i, by the margin note to 8.8)
    set d := finrank ℝ V
    have hlin : ∀ μ : ℝ, aeval T (Polynomial.X - Polynomial.C μ) = T - μ • 1 := by
      intro μ; simp [Algebra.algebraMap_eq_smul_one]
    set q : Polynomial ℝ := ∏ k, (Polynomial.X - Polynomial.C (γ k)) ^ d with hq
  --    thus Π (T - (λi) I)^ki = 0, since it is zero for all ei.
    have hq0 : aeval T q = 0 := by
      refine LinearMap.ext_on_range he.2 fun j => ?_
      have hj := (mem_maxGenEigenspace_iff_pow_finrank T (γ j) (e j)).mp (hγ j).2
      rw [hq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul,
        Module.End.mul_apply, map_pow, hlin, hj, map_zero, LinearMap.zero_apply]
  --    so min.poly dividees it. Since it is a product of linear factors
  --    the min.poly must also be a product of linear factors.
    have hdvd : minpoly ℝ T ∣ q := (aeval_eq_zero_iff_minpoly_dvd T q).mp hq0
    have hqs : q.Splits :=
      Polynomial.Splits.prod fun k _ => (Polynomial.Splits.X_sub_C _).pow d
    have hqne : q ≠ 0 := (Polynomial.monic_prod_of_monic _ _
      fun k _ => (Polynomial.monic_X_sub_C _).pow d).ne_zero
    exact exists_eq_prod_X_sub_C_of_splits
      (minpoly.monic (Algebra.IsIntegral.isIntegral T)) (hqs.of_dvd hqne hdvd)
  -- <= proof of 8.9 uses ℂ only to guarantee at least one eigenvalue
  --    using minpoly we know that each γ i is an eigenvalue of T
  --    so we can use that and reuse the rest of the proof of 8.9
  --    we also need to show that the restriction of T to a subspace
  --    also a min poly that satisfies the same property.
  --    but we have shown that restricted operators have min poly
  --    that divides the min poly of T, hence still linear factors.
  · intro hP
    obtain ⟨ι, _, b, hb⟩ := exists_basis_maxGenEigenspace_of_minpoly_eq_prod _ T hP rfl
    refine ⟨_, _, isBasis_comp_equivFin b, fun k => ?_⟩
    obtain ⟨γ, hγ⟩ := hb ((Fintype.equivFin ι).symm k)
    exact ⟨γ, b.ne_zero _, hγ⟩

/-- 8A.12 -/
theorem exercise_8A_12 [Finite F V] (T : V →ₗ[F] V)
    (h : ∀ v : V, v ≠ 0 → ∃ γ : F, IsGeneralizedEigenvector T γ v) :
    ∃ γ : F, IsNilpotent (T - γ • (1 : Module.End F V)) := by
  -- first will show that the γ for each v is unique.
  -- Assume that exist v, w s.t. γ and γ' are distinct eigenvalues
  -- (T - γ • I)^dim V v = 0 and (T - γ' • I)^dim V w = 0 for some k, l
  -- consider v + w, which should also have
  -- (T - γ'' I)^dim V (v + w) = 0 for some γ''
  -- (v + w ≠ 0, else w = -v would be a generalized eigenvector for γ too, contradicting 8.11)
  -- case 1) y'' ≠ y and y'' ≠ y', by 8.12, that would imply v,w,v+w are LI, a contradiction.
  -- case 2) y'' = y, then (T - γ I)^dim V (v + w) = (T - γ I)^dim V w = 0
  --   which contradicts that a single vector can be a generalized eigenvector for two distinct eigenvalues.
  -- case 3) by symmetry.
  -- so we showed that the γ for each v is unique.
  have huniq : ∀ (v w : V) (γ γ' : F), IsGeneralizedEigenvector T γ v →
      IsGeneralizedEigenvector T γ' w → γ = γ' := by
    intro v w γ γ' hv hw
    by_contra hne
    have hvw : v + w ≠ 0 := by
      intro h0
      have hwv : w = -v := eq_neg_of_add_eq_zero_right h0
      exact hne (generalizedEigenvector_unique_eigenvalue T
        ⟨hw.1, hwv ▸ Submodule.neg_mem _ hv.2⟩ hw)
    obtain ⟨γ'', hγ''⟩ := h (v + w) hvw
    by_cases h1 : γ'' = γ
    · -- case 2
      subst h1
      have hwmem : w ∈ maxGenEigenspace T γ'' := by
        simpa using Submodule.sub_mem _ hγ''.2 hv.2
      exact hne (generalizedEigenvector_unique_eigenvalue T ⟨hw.1, hwmem⟩ hw)
    by_cases h2 : γ'' = γ'
    · -- case 3
      subst h2
      have hvmem : v ∈ maxGenEigenspace T γ'' := by
        simpa using Submodule.sub_mem _ hγ''.2 hw.2
      exact hne (generalizedEigenvector_unique_eigenvalue T hv ⟨hv.1, hvmem⟩)
    -- case 1
    have hinj : Function.Injective ![γ, γ', γ''] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [eq_comm]
    have hli := generalizedEigenvectors_linearIndependent T ![γ, γ', γ''] hinj ![v, w, v + w]
      (fun k => by fin_cases k <;> simpa)
    have := Fintype.linearIndependent_iff.mp hli ![1, 1, -1]
      (by simp [Fin.sum_univ_three]; abel)
    simpa using this 0
  -- Thus for each v, (T - γ • I)^dim V v = 0 for a single γ
  -- so(T - γ • I)^dim V  = 0, hence T - γ • I is nilpotent.
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, 1, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨γ, hγ⟩ := h v hv
  refine ⟨γ, finrank F V, LinearMap.ext fun w => ?_⟩
  by_cases hw : w = 0
  · rw [hw, map_zero, map_zero]
  obtain ⟨γ', hγ'⟩ := h w hw
  obtain rfl := huniq v w γ γ' hγ hγ'
  rw [LinearMap.zero_apply]
  exact (mem_maxGenEigenspace_iff_pow_finrank T γ w).mp hγ'.2

/-- 8A.13 -/
theorem exercise_8A_13 (S T : V →ₗ[F] V) (h : IsNilpotent (S * T)) :
    IsNilpotent (T * S) := by
  -- (ST)^k = 0 for some k, then (TS)^(k+1) = T(ST)^kS = 0, so TS is nilpotent too.
  obtain ⟨k, hk⟩ := h
  have hconj : T * (S * T) ^ k = (T * S) ^ k * T :=
    (SemiconjBy.pow_right (by rw [SemiconjBy, mul_assoc]) k)
  refine ⟨k + 1, ?_⟩
  rw [pow_succ, ← mul_assoc, ← hconj, hk, mul_zero, zero_mul]

/-- 8A.14 A nonzero nilpotent operator is not diagonalizable. -/
theorem exercise_8A_14 [Finite F V] (T : V →ₗ[F] V) (hnil : IsNilpotent T)
    (hne : T ≠ 0) : ¬ IsDiagonalizable T := by
  -- we shown diagonalizable iff minpoly split into distinct linear factors
  -- nilpotent means minpoly is X^k for some k > 1 (since T ≠ 0), which doesn't split
  -- into distinct linear factors (the factor X is repeated).
  classical
  intro hd
  have : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact hne (LinearMap.ext fun v => Subsingleton.elim _ _)
  obtain ⟨s, hs⟩ := (LADR.Section_5D.isDiagonalizable_iff_minpoly_eq_prod_distinct T).mp hd
  obtain ⟨k, hk, hX⟩ := (isNilpotent_iff_minpoly_eq_X_pow T).mp hnil
  have hk2 : 2 ≤ k := by
    by_contra hlt
    obtain rfl : k = 1 := by omega
    have := minpoly.aeval F T
    rw [hX, pow_one, Polynomial.aeval_X] at this
    exact hne this
  have hcount := congrArg (fun p : Polynomial F => p.roots.count 0) (hX.symm.trans hs)
  simp only [Polynomial.roots_X_pow, Polynomial.roots_prod_X_sub_C, Multiset.count_nsmul,
    Multiset.count_singleton_self, mul_one] at hcount
  have := Multiset.nodup_iff_count_le_one.mp s.nodup 0
  omega

/-- 8A.15 Over {lit}`ℂ`, {lit}`T` is diagonalizable iff every generalized
eigenvector of {lit}`T` is an eigenvector of {lit}`T`. -/
theorem exercise_8A_15 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) :
    IsDiagonalizable T ↔
      ∀ (γ : ℂ) (v : V), IsGeneralizedEigenvector T γ v → HasEigenvector T γ v := by
  -- => in some basis T has a diagonal matrix A
  --    Then (T - λI)^k is also diagonal in that basis, for every k
  --    say (T - λI) is diag(a_1, ..., a_n) and v is (v_1, ..., v_n) in that basis
  --    Then (T - λI)^k v = diag(a_1^k, ..., a_n^k) * (v_1, ..., v_n) = 0
  --    implies each a_i^k * v_i = 0, so if v_i ≠ 0, then a_i = 0, hence (T - λI)v = 0
  constructor
  · rintro ⟨n, e, he, hdiag⟩ γ v hv
    set d := fun j => matrixOf he he T j j
    have hTe : ∀ j, T (e j) = d j • e j := LADR.Section_5D.apply_eq_smul_of_isDiag he T hdiag
    set S := T - γ • (1 : Module.End ℂ V) with hS
    have hSe : ∀ k j, (S ^ k) (e j) = (d j - γ) ^ k • e j := by
      intro k j
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hS, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, hTe, ← sub_smul, smul_smul, pow_succ]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (he.2 ▸ Submodule.mem_top : v ∈ Submodule.span ℂ (Set.range e))
    have hSv : ∀ k, (S ^ k) (∑ j, c j • e j) = ∑ j, (c j * (d j - γ) ^ k) • e j := by
      intro k
      simp only [map_sum, map_smul, hSe, smul_smul]
    obtain ⟨hv0, k, -, hk⟩ := (isGeneralizedEigenvector_iff_exists_pow T γ _).mp hv
    have hc := Fintype.linearIndependent_iff.mp he.1 _ ((hSv k).symm.trans hk)
    have hS1 : S (∑ j, c j • e j) = 0 := by
      have := hSv 1
      rw [pow_one] at this
      rw [this]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases mul_eq_zero.mp (hc j) with h | h
      · rw [h, zero_mul, zero_smul]
      · rw [eq_zero_of_pow_eq_zero h, pow_one, mul_zero, zero_smul]
    refine Module.End.hasEigenvector_iff.mpr ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    rw [hS, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hS1
    exact sub_eq_zero.mp hS1
  -- <= over C we has shown that there is a basis of generalized eigenvectors
  --    then since those are also eigenvectors, we have a basis of eigenvectors,
  --    and in ch5 we showed that means T is diagonalizable.
  · intro h
    obtain ⟨n, e, he, hgen⟩ := hasGenEigenvectorBasis T
    refine ⟨n, e, he, LADR.Section_5D.isDiag_matrixOf_of_eigenvectors he T fun j => ?_⟩
    obtain ⟨γ, hγ⟩ := hgen j
    exact ⟨γ, (h γ (e j) hγ).apply_eq_smul⟩

/-- The operator {lit}`S` of 8A.16 (a) — to be found. -/
def S_8A_16a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLinAlgEquiv' !![0, 1; 0, 0]

/-- The operator {lit}`T` of 8A.16 (a) — to be found. -/
def T_8A_16a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLinAlgEquiv' !![0, 0; 1, 0]

/-- 8A.16 (a) Nilpotent {lit}`S, T` such that neither {lit}`S + T` nor {lit}`ST`
is nilpotent. -/
theorem exercise_8A_16a :
    IsNilpotent S_8A_16a ∧ IsNilpotent T_8A_16a ∧ ¬ IsNilpotent (S_8A_16a + T_8A_16a) ∧
      ¬ IsNilpotent (S_8A_16a * T_8A_16a) := by
  -- S^2 and T^2 = 0
  -- (S + T) = [[0, 1], [1, 0]], but (S + T)^2 = [[1, 0], [0, 1]] = I,
  -- so any power of (S + T) will not be zero, hence it is not nilpotent.
  -- (S * T) = [[1, 0], [0, 0]], so (S * T)^2 = (S * T) ≠ 0, hence ST^k = ST ≠ 0, not nilpotent.
  have hS : S_8A_16a = Matrix.toLinAlgEquiv' !![0, 1; 0, 0] := rfl
  have hT : T_8A_16a = Matrix.toLinAlgEquiv' !![0, 0; 1, 0] := rfl
  refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, ?_, ?_⟩
  · rw [hS, ← map_pow, show (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two],
      map_zero]
  · rw [hT, ← map_pow, show (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two],
      map_zero]
  · rintro ⟨k, hk⟩
    have h2 : (S_8A_16a + T_8A_16a) ^ 2 = 1 := by
      rw [hS, hT, ← map_add, ← map_pow, show (!![0, 1; 0, 0] + !![0, 0; 1, 0] :
          Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sq, Matrix.mul_apply, Fin.sum_univ_two],
        map_one]
    have h10 : (1 : Module.End ℝ (Fin 2 → ℝ)) = 0 := by
      rw [← one_pow k, ← h2, ← pow_mul, mul_comm, pow_mul, hk, zero_pow two_ne_zero]
    exact one_ne_zero h10
  · set P := S_8A_16a * T_8A_16a with hP
    have hPm : P = Matrix.toLinAlgEquiv' !![1, 0; 0, 0] := by
      rw [hP, hS, hT, ← map_mul]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hP2 : P ^ 2 = P := by
      rw [hPm, ← map_pow]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hP0 : P ≠ 0 := by
      rw [hPm]
      intro h0
      have := congrFun (congrFun ((map_eq_zero_iff _ Matrix.toLinAlgEquiv'.injective).mp h0) 0) 0
      simp at this
    have hPk : ∀ j, P ^ (j + 1) = P := by
      intro j
      induction j with
      | zero => rw [zero_add, pow_one]
      | succ j ih => rw [pow_succ, ih, ← sq, hP2]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact one_ne_zero (pow_zero P ▸ hk)
    | succ j => exact hP0 (hPk j ▸ hk)

/-- 8A.16 (b) -/
@[avoiding Commute.isNilpotent_add]
theorem exercise_8A_16b (S T : V →ₗ[F] V) (hS : IsNilpotent S) (hT : IsNilpotent T)
    (hcomm : Commute S T) : IsNilpotent (S + T) ∧ IsNilpotent (S * T) := by
  -- assume S^dimV = 0 and T^dimV = 0
  -- (S + T)^2dimV = ∑i, binom(2dimV, i) * (S^i * T^(2dimV - i)) (when S and T commute so we can collect terms)
  -- thus at least one of S or T will have an exponent greater than or equal to dimV, making that term zero.
  -- so (S + T)^(2dimV) = 0, hence S + T is nilpotent.
  -- (ST)^dimV = S^dimV * T^dimV = 0 * 0 = 0, hence ST is nilpotent. (again only true when commute)
  -- (V need not be finite-dimensional here, so use S^a = 0, T^b = 0 and (S + T)^(a+b) instead)
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  refine ⟨⟨a + b, ?_⟩, ⟨a, ?_⟩⟩
  · rw [hcomm.add_pow]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases le_or_gt a i with hai | hai
    · rw [pow_eq_zero_of_le hai ha, zero_mul, zero_mul]
    · rw [pow_eq_zero_of_le (by omega : b ≤ a + b - i) hb, mul_zero, zero_mul]
  · rw [hcomm.mul_pow, ha, zero_mul]

/-- 8A.17 (a) If {lit}`Tᵐ = 0`, then {lit}`I − T` is invertible and
{lit}`(I − T)⁻¹ = I + T + ⋯ + Tᵐ⁻¹`. -/
theorem exercise_8A_17 (T : V →ₗ[F] V) {m : ℕ} (hT : T ^ m = 0) :
    IsUnit (1 - T) ∧ Ring.inverse (1 - T) = ∑ i ∈ Finset.range m, T ^ i := by
  -- (I - T) * (I + T + ⋯ + T^(m-1)) = I - T^m = I - 0 = I
  -- similarly (I + T + ⋯ + T^(m-1)) * (I - T) = I - T^m = I - 0 = I
  -- so (I - T) is invertible with inverse I + T + ⋯ + T^(m-1)
  have h1 : (1 - T) * ∑ i ∈ Finset.range m, T ^ i = 1 := by
    rw [mul_neg_geom_sum, hT, sub_zero]
  have h2 : (∑ i ∈ Finset.range m, T ^ i) * (1 - T) = 1 := by
    rw [geom_sum_mul_neg, hT, sub_zero]
  let u : (Module.End F V)ˣ := ⟨1 - T, ∑ i ∈ Finset.range m, T ^ i, h1, h2⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

/-! 8A.17 (b) asks how one would guess the formula above; it has no formal
content. -/

/-- 8A.18 -/
theorem exercise_8A_18 [Finite F V] (T : V →ₗ[F] V) (hnil : IsNilpotent T) :
    T ^ (1 + finrank F (range T)) = 0 := by
  -- since nilpotent, range T^dimV = {0}
  -- so dim range T^i must start at dim range T and drop to 0
  -- in at most dim range T + 1 steps
  -- since if at any it equals, all subsequence will also equal
  -- so at most dim range T + 1 steps, the sequence will have to reach 0.
  set r := finrank F (range T)
  have hzero : ∀ k, finrank F V ≤ k → T ^ k = 0 := fun k hk =>
    pow_eq_zero_of_le hk (pow_finrank_eq_zero_of_isNilpotent T hnil)
  have hdrop : ∀ i, range (T ^ (i + 1)) = ⊥ ∨ i + finrank F (range (T ^ (i + 1))) ≤ r := by
    intro i
    induction i with
    | zero => right; rw [zero_add, pow_one]
    | succ i ih =>
      rcases ih with hbot | hle
      · left
        exact eq_bot_iff.mpr (hbot ▸ exercise_8A_6 T (i + 1))
      · by_cases heq : range (T ^ (i + 1)) = range (T ^ (i + 1 + 1))
        · -- equality at a nonzero range would freeze the chain, but it reaches {0}
          left
          rw [← heq, ← exercise_8A_7 T (i + 1) heq (finrank F V + (i + 2)) (by omega),
            hzero _ (by omega), LinearMap.range_zero]
        · right
          have := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (exercise_8A_6 T (i + 1)) fun h => heq h.symm)
          omega
  have hbot : range (T ^ (r + 1)) = ⊥ := by
    rcases hdrop r with h | h
    · exact h
    · exact Submodule.finrank_eq_zero.mp (by omega)
  rw [add_comm, ← LinearMap.range_eq_bot]
  exact hbot

/-- 8A.19 -/
theorem exercise_8A_19 [Finite F V] (T : V →ₗ[F] V) (hnil : ¬ IsNilpotent T) :
    IsCompl (ker (T ^ (finrank F V - 1))) (range (T ^ (finrank F V - 1))) := by
  -- enough to show that intersection is {0}, since by dimension count, we get all of V.
  -- a lemma to prove is if not nilpotent, ker (T ^ finrank F V) = ker (T ^ (finrank F V - 1))
  --   since not nilpotent, ker T^dimV ≠ V, the chain of kernels must stabilize before reaching dim V.
  --   hence at the last step it is stable, i.e., ker (T ^ finrank F V) = ker (T ^ (finrank F V - 1))
  -- assume v ∈ ker (T ^ (finrank F V - 1)) ∩ range (T ^ (finrank F V - 1))
  -- then v = T ^ (finrank F V - 1) w for some w
  -- then T ^ (finrank F V - 1) v = T ^ (finrank F V - 1) (T ^ (finrank F V - 1) w) = T ^ (2 * (finrank F V - 1)) w = 0
  -- so w ∈ ker (T ^ (2 * (finrank F V - 1)))
  -- which equals ker (T ^ finrank F V) (special case for dim V = 1, there ker T^0 = {0} and range T^0 = V)
  -- so w ∈ ker (T ^ (finrank F V - 1)), hence v = T ^ (finrank F V - 1) w = 0, proving the intersection is {0}.
  set n := finrank F V with hn
  have hn0 : 1 ≤ n := by
    by_contra h0
    have : Subsingleton V := Module.finrank_zero_iff (R := F).mp (by omega)
    exact hnil ⟨1, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  -- the lemma: ker T^(n-1) = ker T^n
  have hkey : ker (T ^ (n - 1)) = ker (T ^ (n - 1 + 1)) := by
    have hlt : finrank F (ker (T ^ n)) < n := by
      refine Submodule.finrank_lt (fun htop => hnil ⟨n, ?_⟩)
      exact LinearMap.ker_eq_top.mp htop
    by_contra hne
    have hstrict : ∀ j ≤ n - 1, ker (T ^ j) < ker (T ^ (j + 1)) := by
      intro j hj
      refine lt_of_le_of_ne (ker_pow_le_ker_pow_succ T j) fun hj' => hne ?_
      have h1 := ker_pow_stabilizes T hj' (n - 1 - j)
      have h2 := ker_pow_stabilizes T hj' (n - 1 + 1 - j)
      rw [show j + (n - 1 - j) = n - 1 by omega] at h1
      rw [show j + (n - 1 + 1 - j) = n - 1 + 1 by omega] at h2
      rw [h1, h2]
    have hdim : ∀ j ≤ n, j ≤ finrank F (ker (T ^ j)) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := Submodule.finrank_lt_finrank_of_lt (hstrict j (by omega))
        have h2 := ih (by omega)
        omega
    have := hdim n le_rfl
    omega
  have hdis : Disjoint (ker (T ^ (n - 1))) (range (T ^ (n - 1))) := by
    rw [Submodule.disjoint_def]
    rintro v hv ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add] at hv
    have hw : w ∈ ker (T ^ (n - 1)) := by
      rw [← ker_pow_stabilizes T hkey (n - 1), LinearMap.mem_ker]
      exact hv
    exact LinearMap.mem_ker.mp hw
  exact ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _
    (LADR.Section_3B.finrank_ker_add_finrank_range (T ^ (n - 1))).ge hdis)⟩

/-- 8A.20 On an inner product space, a normal nilpotent operator is {lit}`0`. -/
theorem exercise_8A_20 {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    (hN : IsStarNormal T) (hnil : IsNilpotent T) : T = 0 := by
  -- we have shown for normal opearators ker T = ker T^k for all k
  -- but then nilpotent means ker T^k = V for some k, hence ker T = V
  -- hence T = 0
  obtain ⟨k, hk⟩ := hnil
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · -- T^0 = I = 0, so E = {0}
    ext v
    have : v = 0 := by simpa using LinearMap.congr_fun hk v
    simp [this]
  · have hker := (LADR.Section_7A.exercise_7A_27 hN k hpos).1
    rw [hk, LinearMap.ker_zero] at hker
    exact LinearMap.ker_eq_top.mp hker.symm

/-- 8A.21 -/
theorem exercise_8A_21 [Finite F V] (T : V →ₗ[F] V)
    (h : ker (T ^ (finrank F V - 1)) ≠ ker (T ^ finrank F V)) :
    IsNilpotent T ∧
      ∀ k : ℕ, k ≤ finrank F V → finrank F (ker (T ^ k)) = k := by
  -- if ker T^k hasn't stabilized at k - 1 to k
  -- it hasn't stabalized at any step before,
  -- but those are dim V steps, hence the only possible sequence is
  -- 0 < 1 < 2 < ... < dim V - 1 < dim V, hence ker T^dimV = V
  -- hence T is nilpotent.
  set n := finrank F V with hn
  have hn0 : 1 ≤ n := by
    by_contra h0
    exact h (by rw [show n - 1 = n by omega])
  -- no step j < n is an equality, else by 8.2 ker T^(n-1) = ker T^n
  have hstrict : ∀ j ≤ n - 1, ker (T ^ j) < ker (T ^ (j + 1)) := by
    intro j hj
    refine lt_of_le_of_ne (ker_pow_le_ker_pow_succ T j) fun hj' => h ?_
    have h1 := ker_pow_stabilizes T hj' (n - 1 - j)
    have h2 := ker_pow_stabilizes T hj' (n - j)
    rw [show j + (n - 1 - j) = n - 1 by omega] at h1
    rw [show j + (n - j) = n by omega] at h2
    rw [h1, h2]
  -- each step adds at least one dimension
  have hgap : ∀ j ≤ n, ∀ i ≤ j,
      finrank F (ker (T ^ i)) + (j - i) ≤ finrank F (ker (T ^ j)) := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              simp
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with hij | hij
      · have h1 := ih (by omega) i (by omega)
        have h2 := Submodule.finrank_lt_finrank_of_lt (hstrict j (by omega))
        omega
      · obtain rfl : i = j + 1 := by omega
        simp
  -- hence the only possible sequence is 0, 1, …, dim V
  have hexact : ∀ k ≤ n, finrank F (ker (T ^ k)) = k := by
    intro k hk
    have h1 := hgap k hk 0 (Nat.zero_le _)
    have h2 := hgap n le_rfl k hk
    have h3 := Submodule.finrank_le (ker (T ^ n))
    omega
  refine ⟨⟨n, ?_⟩, hexact⟩
  exact LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq (hexact n le_rfl))

/-- 8A.22 -/
theorem exercise_8A_22 (T : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
    (h : range (T ^ 4) ≠ range (T ^ 5)) : IsNilpotent T := by
  -- translate to kernels using eq 9, and then apply 21
  have hker : ker (T ^ 4) ≠ ker (T ^ (4 + 1)) := fun he => h ((exercise_8A_9 T 4).mp he)
  have hdim : finrank ℂ (Fin 5 → ℂ) = 5 := by simp
  refine (exercise_8A_21 T ?_).1
  rw [hdim]
  exact hker

/-- The operator of 8A.23 — to be found. -/
-- use 90deg rotation in xy, and zero in z direction
-- T(x,y,z) = (-y, x, 0)
-- 0 is the only eigenvalue, but T^5 = T ≠ 0 (T^4 is the projection onto the xy-plane), hence not nilpotent.
def T_8A_23 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![-v 1, v 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- 8A.23 An operator on a real vector space whose only eigenvalue is {lit}`0`
but which is not nilpotent. -/
theorem exercise_8A_23 :
    HasEigenvalue T_8A_23 0 ∧ (∀ γ : ℝ, HasEigenvalue T_8A_23 γ → γ = 0) ∧
      ¬ IsNilpotent T_8A_23 := by
  refine ⟨?_, ?_, ?_⟩
  · -- e₃ is an eigenvector for 0
    refine Module.End.hasEigenvalue_iff_exists.mpr ⟨![0, 0, 1], ?_, ?_⟩
    · intro h; have := congrFun h 2; simp at this
    · funext i; fin_cases i <;> simp [T_8A_23]
  · -- T v = γ v forces γ v₂ = 0, and (1 + γ²) v₁ = 0, so v = 0 unless γ = 0
    intro γ hγ
    obtain ⟨v, hv, hTv⟩ := Module.End.hasEigenvalue_iff_exists.mp hγ
    by_contra hγ0
    have h0 := congrFun hTv 0
    have h1 := congrFun hTv 1
    have h2 := congrFun hTv 2
    simp [T_8A_23] at h0 h1 h2
    have hv2 : v 2 = 0 := h2.resolve_left hγ0
    have hv1 : v 1 = 0 := by
      have : (1 + γ ^ 2) * v 1 = 0 := by linear_combination -h0 - γ * h1
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have hv0 : v 0 = 0 := by rw [hv1, mul_zero] at h1; exact h1
    exact hv (funext fun i => by fin_cases i <;> simp [hv0, hv1, hv2])
  · -- T^5 = T, so T^(4k+1) = T for all k; if T^k = 0 then T = T^(4k+1) = 0
    have h5 : T_8A_23 ^ 5 = T_8A_23 := by
      apply LinearMap.ext
      intro v
      funext i
      fin_cases i <;> simp [pow_succ, Module.End.mul_apply, T_8A_23]
    have hcyc : ∀ k, T_8A_23 ^ (4 * k + 1) = T_8A_23 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, pow_add, ih, ← pow_succ',
          h5]
    have hne : T_8A_23 ≠ 0 := by
      intro h
      have := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 1
      simp [T_8A_23] at this
    rintro ⟨k, hk⟩
    apply hne
    rw [← hcyc k, show 4 * k + 1 = k + (3 * k + 1) by ring, pow_add, hk, zero_mul]

/-! 8A.24 For each operator of Example 8.15, find a basis putting it into the
form of 8.18(c). -/

/-- The basis of {lit}`F⁴` for 8A.24 (a) — to be found. -/
-- in the standard basis the matrix
-- (0 0 0 0; 0 0 0 0; 1 0 0 0; 0 1 0 0)
-- which is lower triangular, so just take the standard basis backwards
-- e4, e3, e2, e1
def basis_8A_24a (F : Type*) [Field F] : Fin 4 → (Fin 4 → F) :=
  fun i => Pi.single (Fin.rev i) 1

theorem exercise_8A_24a :
    ∃ hv : IsBasis F (basis_8A_24a F),
      IsUpperTriangular (matrixOf hv hv (T_8_15a F)) ∧
        ∀ k, matrixOf hv hv (T_8_15a F) k k = 0 := by
  -- the standard basis, reordered
  have hv : IsBasis F (basis_8A_24a F) := by
    refine ⟨(LADR.Section_2B.isBasis_stdBasis 4).1.comp _ Fin.rev_injective, ?_⟩
    show Submodule.span F
      (Set.range ((fun k : Fin 4 => (Pi.single k 1 : Fin 4 → F)) ∘ Fin.rev)) = ⊤
    rw [Fin.rev_surjective.range_comp]
    exact (LADR.Section_2B.isBasis_stdBasis 4).2
  -- T e4 = T e3 = 0, T e2 = e4, T e1 = e3
  have hT : ∀ k, T_8_15a F (basis_8A_24a F k) =
      if k = 2 then basis_8A_24a F 0 else if k = 3 then basis_8A_24a F 1 else 0 := by
    intro k
    funext i
    fin_cases k <;> fin_cases i <;> simp [T_8_15a, basis_8A_24a]
  set b := hv.toModuleBasis
  have hb : ∀ i, b i = basis_8A_24a F i := LADR.Section_2B.IsBasis.toModuleBasis_apply hv
  have hentry : ∀ j k, matrixOf hv hv (T_8_15a F) j k =
      if (k = 2 ∧ j = 0) ∨ (k = 3 ∧ j = 1) then 1 else 0 := by
    intro j k
    rw [LADR.Section_3C.matrixOf_apply, hT]
    by_cases h2 : k = 2
    · subst h2
      simp only [↓reduceIte]
      rw [← hb 0, b.repr_self]
      fin_cases j <;> simp
    by_cases h3 : k = 3
    · simp only [h2, ↓reduceIte]
      subst h3
      simp only [↓reduceIte]
      rw [← hb 1, b.repr_self]
      fin_cases j <;> simp
    simp [h2, h3]
  refine ⟨hv, fun j k hkj => ?_, fun k => ?_⟩
  · rw [hentry]
    fin_cases j <;> fin_cases k <;> simp_all
  · rw [hentry]
    fin_cases k <;> simp

/-- The basis of {lit}`F³` for 8A.24 (b) — to be found. -/
-- ker T = span {3, 1, 2}
-- ker T^2 = ker (-54 54 54, -18 18 18; -36 36 36) = orth (-1,1,1) = span {(1,1,0), (1,0,1) }
-- so pick b3 to be outside ker T^2 - e.g. (1,1,1)
-- then b2 can be in ker T^2 - e.g. (1,0,1)
--   ((1,1,0) also works over ℝ, but then det(b1, b2, b3) = 2, which fails in characteristic 2;
--    with (1,0,1) and b3 = (1,0,0) the determinant is 1, so it is a basis over every field)
-- and b1 can be in ker T - e.g. (3,1,2)
-- so b1 = (3,1,2), b2 = (1,0,1), b3 = (1,0,0)
-- now the matrix is col1 = Tb1 = 0
-- col2 = Tb2 = (-3,-1,-2) = -b1
-- col3 = Tb3 = (-3,-7,4) = -7 b1 + 18 b2
def basis_8A_24b (F : Type*) [Field F] : Fin 3 → (Fin 3 → F) :=
  ![![3, 1, 2], ![1, 0, 1], ![1, 0, 0]]

theorem exercise_8A_24b :
    ∃ hv : IsBasis F (basis_8A_24b F),
      IsUpperTriangular (matrixOf hv hv (Matrix.toLinAlgEquiv' (A_8_15b F))) ∧
        ∀ k, matrixOf hv hv (Matrix.toLinAlgEquiv' (A_8_15b F)) k k = 0 := by
  set b := basis_8A_24b F with hb_def
  set T := Matrix.toLinAlgEquiv' (A_8_15b F) with hT_def
  have hv : IsBasis F b := by
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      have h2 := congrFun hg 2
      simp [Fin.sum_univ_three, hb_def, basis_8A_24b] at h0 h1 h2
      have e1 : g 1 = 0 := by linear_combination h2 - 2 * h1
      have e2 : g 2 = 0 := by linear_combination h0 - h2 - h1
      intro i
      fin_cases i
      exacts [h1, e1, e2]
    · rw [LADR.Section_2A.Spans, eq_top_iff]
      intro x _
      rw [Submodule.mem_span_range_iff_exists_fun]
      -- coordinates of x: (x₂, x₃ - 2x₂, x₁ - x₂ - x₃)
      refine ⟨![x 1, x 2 - 2 * x 1, x 0 - x 1 - x 2], ?_⟩
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, hb_def, basis_8A_24b] <;> ring
  -- T b1 = 0, T b2 = -b1, T b3 = -7 b1 + 18 b2
  have hT0 : T (b 0) = 0 := by
    funext i
    fin_cases i <;> simp [hT_def, hb_def, basis_8A_24b, A_8_15b, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;> norm_num
  have hT1 : T (b 1) = -b 0 := by
    funext i
    fin_cases i <;> simp [hT_def, hb_def, basis_8A_24b, A_8_15b, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;> norm_num
  have hT2 : T (b 2) = (-7 : F) • b 0 + (18 : F) • b 1 := by
    funext i
    fin_cases i <;> simp [hT_def, hb_def, basis_8A_24b, A_8_15b, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;> norm_num
  set B := hv.toModuleBasis
  have hB : ∀ i, B i = b i := LADR.Section_2B.IsBasis.toModuleBasis_apply hv
  have hcol : ∀ j k, matrixOf hv hv T j k = B.repr (T (b k)) j :=
    LADR.Section_3C.matrixOf_apply hv hv T
  have c0 : ∀ j, matrixOf hv hv T j 0 = 0 := by
    intro j; rw [hcol, hT0, map_zero, Finsupp.zero_apply]
  have c1 : ∀ j, matrixOf hv hv T j 1 = -(Finsupp.single 0 1 : Fin 3 →₀ F) j := by
    intro j; rw [hcol, hT1, ← hB 0, map_neg, B.repr_self, Finsupp.neg_apply]
  have c2 : ∀ j, matrixOf hv hv T j 2 =
      (-7 : F) * (Finsupp.single 0 1 : Fin 3 →₀ F) j +
        (18 : F) * (Finsupp.single 1 1 : Fin 3 →₀ F) j := by
    intro j
    rw [hcol, hT2, ← hB 0, ← hB 1, map_add, map_smul, map_smul, B.repr_self, B.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨hv, fun j k hkj => ?_, fun k => ?_⟩
  · fin_cases k
    · exact c0 j
    · show matrixOf hv hv T j 1 = 0
      rw [c1]
      fin_cases j <;> simp_all
    · have := j.isLt
      rw [Fin.lt_def] at hkj
      simp at hkj
      omega
  · fin_cases k
    · exact c0 0
    · show matrixOf hv hv T 1 1 = 0
      rw [c1]; simp
    · show matrixOf hv hv T 2 2 = 0
      rw [c2]; simp

/-- The basis of {lit}`𝒫ₘ(ℝ)` for 8A.24 (c) — to be found. -/
-- in the standard basis, 1, x, x^2, ..., x^m
-- the matrix is (0 1 0 ... 0
--                0 0 2 ... 0
--                ...........
--                0 0 0 ... m
--                0 0 0 ... 0)
-- so already in the form of an upper triangular matrix with zeros on the diagonal.
noncomputable def basis_8A_24c (m : ℕ) : Fin (m + 1) → Polynomial.degreeLT ℝ (m + 1) :=
  ⇑(Polynomial.degreeLT.basis ℝ (m + 1))

theorem exercise_8A_24c (m : ℕ)
    (D : Polynomial.degreeLT ℝ (m + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (m + 1))
    (hD : ∀ p : Polynomial.degreeLT ℝ (m + 1),
      (D p : Polynomial ℝ) = Polynomial.derivative (p : Polynomial ℝ)) :
    ∃ hv : IsBasis ℝ (basis_8A_24c m),
      IsUpperTriangular (matrixOf hv hv D) ∧ ∀ k, matrixOf hv hv D k k = 0 := by
  have hv : IsBasis ℝ (basis_8A_24c m) := LADR.Section_2B.isBasis_polyMono (m + 1)
  have hrepr : ∀ (P : Polynomial.degreeLT ℝ (m + 1)) i,
      hv.toModuleBasis.repr P i = (P : Polynomial ℝ).coeff i :=
    LADR.Section_2B.isBasis_polyMono_repr (m + 1)
  -- D x^k = k x^(k-1): the only nonzero entries are (k - 1, k), just above the diagonal
  have hentry : ∀ j k, matrixOf hv hv D j k = if (j : ℕ) + 1 = k then (j : ℝ) + 1 else 0 := by
    intro j k
    rw [LADR.Section_3C.matrixOf_apply, hrepr, hD, basis_8A_24c,
      Polynomial.degreeLT.basis_val, Polynomial.coeff_derivative, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hv, fun j k hkj => ?_, fun k => ?_⟩
  · rw [hentry, ite_eq_right_iff]
    intro h
    have := Fin.lt_def.mp hkj
    omega
  · rw [hentry, ite_eq_right_iff]
    intro h
    omega

/-- 8A.25 On an inner product space, a nilpotent operator has an orthonormal
basis giving the form of 8.18(c). -/
theorem exercise_8A_25 {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E] (T : E →ₗ[𝕜] E)
    (hT : IsNilpotent T) :
    ∃ (n : ℕ) (e : Fin n → E) (_ : Orthonormal 𝕜 e) (hb : IsBasis 𝕜 e),
      IsUpperTriangular (matrixOf hb hb T) ∧ ∀ k, matrixOf hb hb T k k = 0 := by
  -- we already showed that a nilpotent operator has a basis putting it into the form of 8.18(c)
  -- to make it orthonormal, we can apply the Gram-Schmidt process to the basis obtained from the previous result.
  -- we know that the Gram-Schmidt process preserves the upper triangular form.
  -- finally to show the diagonal entries remain zero, use the fact that they
  -- are always equal to the eigenvalues, which are zero for a nilpotent operator.
  obtain ⟨m, v, hv, hA, -⟩ := exists_strictUpperTriangular_of_nilpotent T hT
  obtain ⟨n, e, hb, hU⟩ :=
    LADR.Section_6B.exists_orthonormal_upperTriangular T ⟨m, v, hv, hA⟩
  refine ⟨n, e, e.orthonormal, hb, hU, fun k => ?_⟩
  exact eigenvalue_eq_zero_of_isNilpotent T hT
    ((isEigenvalue_iff_diag hb T hU _).mpr ⟨k, rfl⟩)

end LADR.Section_8A
