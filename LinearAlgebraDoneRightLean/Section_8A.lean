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
    | zero => simp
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
  sorry

/-- 8A.2 -/
theorem exercise_8A_2 (T : V →ₗ[F] V) {m : ℕ} (hm : 0 < m) (v : V)
    (h1 : (T ^ (m - 1)) v ≠ 0) (h2 : (T ^ m) v = 0) :
    LinearIndependent F (fun k : Fin m => (T ^ (k : ℕ)) v) := by
  sorry

/-- 8A.3 -/
theorem exercise_8A_3 [Finite F V] (T : V →ₗ[F] V) :
    IsCompl (ker T) (range T) ↔ ker (T ^ 2) = ker T := by
  sorry

/-- 8A.4 -/
theorem exercise_8A_4 [Finite F V] (T : V →ₗ[F] V) (γ : F) (m : ℕ) (hm : 0 < m)
    (h : (Polynomial.X - Polynomial.C γ) ^ m ∣ minpoly F T) :
    m ≤ finrank F (ker ((T - γ • (1 : Module.End F V)) ^ m)) := by
  sorry

/-- 8A.5 -/
theorem exercise_8A_5 [Finite F V] (T : V →ₗ[F] V) (m : ℕ) :
    finrank F (ker (T ^ m)) ≤ m * finrank F (ker T) := by
  sorry

/-- 8A.6 -/
theorem exercise_8A_6 (T : V →ₗ[F] V) (k : ℕ) :
    range (T ^ (k + 1)) ≤ range (T ^ k) := by
  sorry

/-- 8A.7 -/
theorem exercise_8A_7 (T : V →ₗ[F] V) (m : ℕ)
    (h : range (T ^ m) = range (T ^ (m + 1))) (k : ℕ) (hk : m < k) :
    range (T ^ k) = range (T ^ m) := by
  sorry

/-- 8A.8 -/
theorem exercise_8A_8 [Finite F V] (T : V →ₗ[F] V) (k : ℕ) :
    range (T ^ (finrank F V + k)) = range (T ^ finrank F V) := by
  sorry

/-- 8A.9 -/
theorem exercise_8A_9 [Finite F V] (T : V →ₗ[F] V) (m : ℕ) :
    ker (T ^ m) = ker (T ^ (m + 1)) ↔ range (T ^ m) = range (T ^ (m + 1)) := by
  sorry

/-- 8A.10 {lit}`T(w, z) = (z, 0)` on {lit}`ℂ²`: find all generalized
eigenvectors. -/
def T_ex_8A_10 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The set of generalized eigenvectors of {lit}`T_ex_8A_10` — to be
determined. -/
def genEigenvectors_8A_10 : Set (Fin 2 → ℂ) := sorry

theorem exercise_8A_10 (v : Fin 2 → ℂ) :
    (∃ γ : ℂ, IsGeneralizedEigenvector T_ex_8A_10 γ v) ↔
      v ∈ genEigenvectors_8A_10 := by
  sorry

/-- 8A.11 (stated for {lit}`F = ℝ`; the case {lit}`F = ℂ` follows from 5.27(b)
and 8.9). There is a basis of generalized eigenvectors iff the minimal
polynomial is a product of linear factors. -/
theorem exercise_8A_11 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) :
    HasGenEigenvectorBasis T ↔
      ∃ (m : ℕ) (γ : Fin m → ℝ),
        minpoly ℝ T = ∏ i, (Polynomial.X - Polynomial.C (γ i)) := by
  sorry

/-- 8A.12 -/
theorem exercise_8A_12 [Finite F V] (T : V →ₗ[F] V)
    (h : ∀ v : V, v ≠ 0 → ∃ γ : F, IsGeneralizedEigenvector T γ v) :
    ∃ γ : F, IsNilpotent (T - γ • (1 : Module.End F V)) := by
  sorry

/-- 8A.13 -/
theorem exercise_8A_13 (S T : V →ₗ[F] V) (h : IsNilpotent (S * T)) :
    IsNilpotent (T * S) := by
  sorry

/-- 8A.14 A nonzero nilpotent operator is not diagonalizable. -/
theorem exercise_8A_14 [Finite F V] (T : V →ₗ[F] V) (hnil : IsNilpotent T)
    (hne : T ≠ 0) : ¬ IsDiagonalizable T := by
  sorry

/-- 8A.15 Over {lit}`ℂ`, {lit}`T` is diagonalizable iff every generalized
eigenvector of {lit}`T` is an eigenvector of {lit}`T`. -/
theorem exercise_8A_15 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) :
    IsDiagonalizable T ↔
      ∀ (γ : ℂ) (v : V), IsGeneralizedEigenvector T γ v → HasEigenvector T γ v := by
  sorry

/-- The operator {lit}`S` of 8A.16 (a) — to be found. -/
def S_8A_16a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := sorry

/-- The operator {lit}`T` of 8A.16 (a) — to be found. -/
def T_8A_16a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := sorry

/-- 8A.16 (a) Nilpotent {lit}`S, T` such that neither {lit}`S + T` nor {lit}`ST`
is nilpotent. -/
theorem exercise_8A_16a :
    IsNilpotent S_8A_16a ∧ IsNilpotent T_8A_16a ∧ ¬ IsNilpotent (S_8A_16a + T_8A_16a) ∧
      ¬ IsNilpotent (S_8A_16a * T_8A_16a) := by
  sorry

/-- 8A.16 (b) -/
@[avoiding Commute.isNilpotent_add]
theorem exercise_8A_16b (S T : V →ₗ[F] V) (hS : IsNilpotent S) (hT : IsNilpotent T)
    (hcomm : Commute S T) : IsNilpotent (S + T) ∧ IsNilpotent (S * T) := by
  sorry

/-- 8A.17 (a) If {lit}`Tᵐ = 0`, then {lit}`I − T` is invertible and
{lit}`(I − T)⁻¹ = I + T + ⋯ + Tᵐ⁻¹`. -/
theorem exercise_8A_17 (T : V →ₗ[F] V) {m : ℕ} (hm : 0 < m) (hT : T ^ m = 0) :
    IsUnit (1 - T) ∧ Ring.inverse (1 - T) = ∑ i ∈ Finset.range m, T ^ i := by
  sorry

/-! 8A.17 (b) asks how one would guess the formula above; it has no formal
content. -/

/-- 8A.18 -/
theorem exercise_8A_18 [Finite F V] (T : V →ₗ[F] V) (hnil : IsNilpotent T) :
    T ^ (1 + finrank F (range T)) = 0 := by
  sorry

/-- 8A.19 -/
theorem exercise_8A_19 [Finite F V] (T : V →ₗ[F] V) (hnil : ¬ IsNilpotent T) :
    IsCompl (ker (T ^ (finrank F V - 1))) (range (T ^ (finrank F V - 1))) := by
  sorry

/-- 8A.20 On an inner product space, a normal nilpotent operator is {lit}`0`. -/
theorem exercise_8A_20 {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E)
    (hN : IsStarNormal T) (hnil : IsNilpotent T) : T = 0 := by
  sorry

/-- 8A.21 -/
theorem exercise_8A_21 [Finite F V] (T : V →ₗ[F] V)
    (h : ker (T ^ (finrank F V - 1)) ≠ ker (T ^ finrank F V)) :
    IsNilpotent T ∧
      ∀ k : ℕ, k ≤ finrank F V → finrank F (ker (T ^ k)) = k := by
  sorry

/-- 8A.22 -/
theorem exercise_8A_22 (T : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
    (h : range (T ^ 4) ≠ range (T ^ 5)) : IsNilpotent T := by
  sorry

/-- The operator of 8A.23 — to be found. -/
def T_8A_23 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := sorry

/-- 8A.23 An operator on a real vector space whose only eigenvalue is {lit}`0`
but which is not nilpotent. -/
theorem exercise_8A_23 :
    HasEigenvalue T_8A_23 0 ∧ (∀ γ : ℝ, HasEigenvalue T_8A_23 γ → γ = 0) ∧
      ¬ IsNilpotent T_8A_23 := by
  sorry

/-! 8A.24 For each operator of Example 8.15, find a basis putting it into the
form of 8.18(c). -/

/-- The basis of {lit}`F⁴` for 8A.24 (a) — to be found. -/
def basis_8A_24a (F : Type*) [Field F] : Fin 4 → (Fin 4 → F) := sorry

theorem exercise_8A_24a :
    ∃ hv : IsBasis F (basis_8A_24a F),
      IsUpperTriangular (matrixOf hv hv (T_8_15a F)) ∧
        ∀ k, matrixOf hv hv (T_8_15a F) k k = 0 := by
  sorry

/-- The basis of {lit}`F³` for 8A.24 (b) — to be found. -/
def basis_8A_24b (F : Type*) [Field F] : Fin 3 → (Fin 3 → F) := sorry

theorem exercise_8A_24b :
    ∃ hv : IsBasis F (basis_8A_24b F),
      IsUpperTriangular (matrixOf hv hv (Matrix.toLinAlgEquiv' (A_8_15b F))) ∧
        ∀ k, matrixOf hv hv (Matrix.toLinAlgEquiv' (A_8_15b F)) k k = 0 := by
  sorry

/-- The basis of {lit}`𝒫ₘ(ℝ)` for 8A.24 (c) — to be found. -/
noncomputable def basis_8A_24c (m : ℕ) : Fin (m + 1) → Polynomial.degreeLT ℝ (m + 1) := sorry

theorem exercise_8A_24c (m : ℕ)
    (D : Polynomial.degreeLT ℝ (m + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (m + 1))
    (hD : ∀ p : Polynomial.degreeLT ℝ (m + 1),
      (D p : Polynomial ℝ) = Polynomial.derivative (p : Polynomial ℝ)) :
    ∃ hv : IsBasis ℝ (basis_8A_24c m),
      IsUpperTriangular (matrixOf hv hv D) ∧ ∀ k, matrixOf hv hv D k k = 0 := by
  sorry

/-- 8A.25 On an inner product space, a nilpotent operator has an orthonormal
basis giving the form of 8.18(c). -/
theorem exercise_8A_25 {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E] (T : E →ₗ[𝕜] E)
    (hT : IsNilpotent T) :
    ∃ (n : ℕ) (e : Fin n → E) (he : Orthonormal 𝕜 e) (hb : IsBasis 𝕜 e),
      IsUpperTriangular (matrixOf hb hb T) ∧ ∀ k, matrixOf hb hb T k k = 0 := by
  sorry

end LADR.Section_8A
