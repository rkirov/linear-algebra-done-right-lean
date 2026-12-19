module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_1B
public import LinearAlgebraDoneRightLean.Section_3B
public import LinearAlgebraDoneRightLean.Section_5A
public import LinearAlgebraDoneRightLean.Section_5B
public import LinearAlgebraDoneRightLean.Section_8A
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 8B: Generalized Eigenspace Decomposition
-/

@[expose] public section

namespace LADR.Section_8B

open LADR.Section_5A (InvariantUnder ker_aeval_invariant)
open LADR.Section_5B (isEigenvalue_iff_isRoot aeval_eq_zero_iff_minpoly_dvd restrict_pow_coe)
open Module.End (HasEigenvalue HasEigenvector maxGenEigenspace mem_maxGenEigenspace)
open LinearMap (ker range)
open Module (Finite finrank)
open Polynomial (aeval X C)
open LADR.Section_2B (IsBasis)
open LADR.Section_3C (matrixOf matrixOf_apply)
open LADR.Section_5C (IsUpperTriangular)
open LADR.Section_5D (IsDiagonalizable)
open LADR.Section_8A (IsGeneralizedEigenvector mem_maxGenEigenspace_iff_pow_finrank
  exists_strictUpperTriangular_of_nilpotent)

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Generalized Eigenspaces -/

/-! 8.19 Definition: generalized eigenspace {lit}`G(λ, T)`, the set of
{lit}`v` with {lit}`(T − λI)ᵏv = 0` for some positive integer {lit}`k`; mathlib's
{name}`Module.End.maxGenEigenspace` (see 8.8). Every eigenvector is a generalized
eigenvector, so {lit}`E(λ, T) ⊆ G(λ, T)`. -/

theorem eigenspace_le_maxGenEigenspace (T : V →ₗ[F] V) (γ : F) :
    Module.End.eigenspace T γ ≤ maxGenEigenspace T γ := by
  intro v hv
  rw [mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    Module.End.mem_eigenspace_iff.mp hv, sub_self]

/-! 8.20 Description of generalized eigenspaces:
{lit}`G(λ, T) = null(T − λI)^{dim V}` (by 8.1 and 8.3). -/

theorem maxGenEigenspace_eq_ker_pow_finrank [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    maxGenEigenspace T γ = ker ((T - γ • (1 : Module.End F V)) ^ finrank F V) := by
  ext v
  rw [LinearMap.mem_ker]
  exact mem_maxGenEigenspace_iff_pow_finrank T γ v

/-- Margin note to 8.8: a generalized eigenvector belongs to an eigenvalue, because
if {lit}`(T − λI)ᵐ` is not injective then neither is {lit}`T − λI`. -/
theorem hasEigenvalue_of_isGeneralizedEigenvector (T : V →ₗ[F] V) {γ : F} {v : V}
    (h : IsGeneralizedEigenvector T γ v) : HasEigenvalue T γ := by
  classical
  obtain ⟨hv, hmem⟩ := h
  set A := T - γ • (1 : Module.End F V) with hA
  have hex : ∃ k, (A ^ k) v = 0 := (mem_maxGenEigenspace T γ v).mp hmem
  set m := Nat.find hex with hm
  have hmv : (A ^ m) v = 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero, Module.End.one_apply] at hmv
    exact hv hmv
  have hw : (A ^ (m - 1)) v ≠ 0 := Nat.find_min hex (by omega)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (A ^ (m - 1)) v) ⟨?_, hw⟩
  rw [Module.End.mem_eigenspace_iff]
  have h1 : A ((A ^ (m - 1)) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact hmv
  rw [hA, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h1
  exact h1

/-- The distinct eigenvalues {lit}`λ₁, …, λₘ` of {lit}`T`, as a finite set: the
zeros of the minimal polynomial (5.27). -/
noncomputable def eigenvalues (T : V →ₗ[F] V) : Finset F := by
  classical exact (minpoly F T).roots.toFinset

theorem mem_eigenvalues [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    γ ∈ eigenvalues T ↔ HasEigenvalue T γ := by
  classical
  rw [eigenvalues, Multiset.mem_toFinset,
    Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)),
    isEigenvalue_iff_isRoot]

/-! 8.21 Example: for {lit}`T(z₁, z₂, z₃) = (4z₂, 0, 5z₃)` on {lit}`ℂ³` (the
operator of 8.6 and 8.10), {lit}`G(0, T) = {(z₁, z₂, 0)}`,
{lit}`G(5, T) = {(0, 0, z₃)}`, and {lit}`ℂ³ = G(0, T) ⊕ G(5, T)`. -/

section Example_8_21

open LADR.Section_8A (T_8_6 T_8_6_pow_three)

/-- {lit}`(T − 5I)³(z₁, z₂, z₃) = (−125 z₁ + 300 z₂, −125 z₂, 0)`. -/
theorem T_8_21_sub_cube (z : Fin 3 → ℂ) :
    ((T_8_6 ℂ - (5:ℂ) • (1 : Module.End ℂ (Fin 3 → ℂ))) ^ 3) z
      = ![-125 * z 0 + 300 * z 1, -125 * z 1, 0] := by
  funext i
  fin_cases i <;>
    simp [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul,
      T_8_6] <;>
    ring

theorem maxGenEigenspace_zero_8_21 :
    maxGenEigenspace (T_8_6 ℂ) 0 = LinearMap.ker (LinearMap.proj 2) := by
  rw [maxGenEigenspace_eq_ker_pow_finrank]
  simp only [Module.finrank_fin_fun, zero_smul, sub_zero]
  ext z
  simp only [LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · intro h; have := congrFun h 2; simpa [T_8_6_pow_three] using this
  · intro h; funext i; fin_cases i <;> simp [T_8_6_pow_three, h]

theorem maxGenEigenspace_five_8_21 :
    maxGenEigenspace (T_8_6 ℂ) 5 =
      LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj (1 : Fin 3)) := by
  rw [maxGenEigenspace_eq_ker_pow_finrank]
  simp only [Module.finrank_fin_fun]
  ext z
  simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.proj_apply]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [T_8_21_sub_cube, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    have hz1 : z 1 = 0 := by linear_combination (-1/125 : ℂ) * h1
    have hz0 : z 0 = 0 := by linear_combination (-1/125 : ℂ) * h0 + (12/5 : ℂ) * hz1
    exact ⟨hz0, hz1⟩
  · rintro ⟨hz0, hz1⟩; funext i; fin_cases i <;> simp [T_8_21_sub_cube, hz0, hz1]

theorem isCompl_maxGenEigenspace_8_21 :
    IsCompl (maxGenEigenspace (T_8_6 ℂ) 0) (maxGenEigenspace (T_8_6 ℂ) 5) := by
  rw [maxGenEigenspace_zero_8_21, maxGenEigenspace_five_8_21]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro z hzmem
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at hzmem
    obtain ⟨h2, h0, h1⟩ := hzmem
    simp only [Submodule.mem_bot]; funext i; fin_cases i <;> simp_all
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    rw [Submodule.mem_sup]
    exact ⟨![z 0, z 1, 0], by simp [LinearMap.mem_ker], ![0, 0, z 2],
      by simp [Submodule.mem_inf, LinearMap.mem_ker], by funext i; fin_cases i <;> simp⟩

end Example_8_21

/-! 8.22 Generalized eigenspace decomposition. For {lit}`F = ℂ` with distinct
eigenvalues {lit}`λ₁, …, λₘ`: (a) each {lit}`G(λₖ, T)` is invariant under
{lit}`T`; (b) {lit}`(T − λₖI)|_{G(λₖ,T)}` is nilpotent;
(c) {lit}`V = G(λ₁, T) ⊕ ⋯ ⊕ G(λₘ, T)`. Parts (a) and (b) hold over any
field. -/

/-- 8.22 (a), by 8.20 and 5.18 with {lit}`p(z) = (z − λ)^{dim V}`. -/
theorem invariantUnder_maxGenEigenspace [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    InvariantUnder T (maxGenEigenspace T γ) := by
  have h := ker_aeval_invariant T ((X - C γ) ^ finrank F V)
  rwa [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, ← maxGenEigenspace_eq_ker_pow_finrank] at h

/-- {lit}`G(λ, T)` is also invariant under {lit}`T − λI`. -/
theorem invariantUnder_sub_smul [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    InvariantUnder (T - γ • (1 : Module.End F V)) (maxGenEigenspace T γ) := by
  intro u hu
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  exact Submodule.sub_mem _ (invariantUnder_maxGenEigenspace T γ u hu)
    (Submodule.smul_mem _ _ hu)

/-- 8.22 (b): {lit}`((T − λI)|_{G(λ,T)})^{dim V} = 0` by 8.20. -/
theorem isNilpotent_restrict_sub_smul [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    IsNilpotent (invariantUnder_sub_smul T γ).restrict := by
  refine ⟨finrank F V, LinearMap.ext fun u => Subtype.ext ?_⟩
  rw [restrict_pow_coe, LinearMap.zero_apply, Submodule.coe_zero]
  exact (mem_maxGenEigenspace_iff_pow_finrank T γ u).mp u.2

/-- 8.22 (c), first half: the sum of the generalized eigenspaces is direct
(1.45), because generalized eigenvectors for distinct eigenvalues are linearly
independent (8.12). -/
@[avoiding Module.End.independent_maxGenEigenspace, Module.End.independent_genEigenspace]
theorem iSupIndep_maxGenEigenspace [Finite F V] (T : V →ₗ[F] V) :
    iSupIndep (fun γ : F => maxGenEigenspace T γ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hvi⟩ := hne
  set t := s.filter (fun μ => v μ ≠ 0) with ht
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hvi⟩
  let e := t.equivFin
  have hli := LADR.Section_8A.generalizedEigenvectors_linearIndependent T
    (fun k => ((e.symm k : t) : F)) (Subtype.val_injective.comp e.symm.injective)
    (fun k => v (e.symm k))
    (fun k => ⟨(Finset.mem_filter.mp (e.symm k).2).2, hv _ (Finset.mem_filter.mp (e.symm k).2).1⟩)
  have hsum' : ∑ k, (1 : F) • v (e.symm k) = 0 := by
    simp only [one_smul]
    rw [Equiv.sum_comp e.symm (fun μ : t => v μ), Finset.sum_coe_sort t v, ht,
      Finset.sum_filter_ne_zero, hsum]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli _ hsum' (e ⟨i, hit⟩))

/-- 8.22 (c), second half: every vector is a sum of generalized eigenvectors,
since {lit}`V` has a basis of generalized eigenvectors (8.9). -/
@[avoiding Module.End.iSup_maxGenEigenspace_eq_top]
theorem iSup_maxGenEigenspace_eq_top {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) :
    ⨆ μ : eigenvalues T, maxGenEigenspace T μ = ⊤ := by
  obtain ⟨n, v, hv, hgen⟩ := LADR.Section_8A.hasGenEigenvectorBasis T
  rw [eq_top_iff, ← hv.2, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨γ, hγ⟩ := hgen k
  have hmem : γ ∈ eigenvalues T :=
    (mem_eigenvalues T γ).mpr (hasEigenvalue_of_isGeneralizedEigenvector T hγ)
  exact Submodule.mem_iSup_of_mem (⟨γ, hmem⟩ : eigenvalues T) hγ.2

/-- 8.22 (c) {lit}`V = G(λ₁, T) ⊕ ⋯ ⊕ G(λₘ, T)`, indexed by the distinct
eigenvalues. -/
theorem isInternal_maxGenEigenspace {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) :
    DirectSum.IsInternal (fun μ : eigenvalues T => maxGenEigenspace T μ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_maxGenEigenspace T).comp Subtype.val_injective)
    (iSup_maxGenEigenspace_eq_top T)

/-! # Multiplicity of an Eigenvalue -/

/-! 8.23 Definition: multiplicity — the dimension of {lit}`G(λ, T)`,
equivalently {lit}`dim null(T − λI)^{dim V}` (8.20). -/

noncomputable def multiplicity (T : V →ₗ[F] V) (γ : F) : ℕ :=
  finrank F (maxGenEigenspace T γ)

theorem multiplicity_eq_finrank_ker_pow [Finite F V] (T : V →ₗ[F] V) (γ : F) :
    multiplicity T γ =
      finrank F (ker ((T - γ • (1 : Module.End F V)) ^ finrank F V)) := by
  rw [multiplicity, maxGenEigenspace_eq_ker_pow_finrank]

/-- An eigenvalue has positive multiplicity. -/
theorem multiplicity_pos [Finite F V] (T : V →ₗ[F] V) {γ : F} (h : HasEigenvalue T γ) :
    0 < multiplicity T γ := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v, eigenspace_le_maxGenEigenspace T γ hv.1⟩, fun h => hv.2 (congrArg Subtype.val h)⟩

/-- A scalar that is not an eigenvalue has multiplicity {lit}`0`. -/
theorem multiplicity_eq_zero [Finite F V] (T : V →ₗ[F] V) {γ : F} (h : ¬ HasEigenvalue T γ) :
    multiplicity T γ = 0 := by
  by_contra hne
  obtain ⟨⟨v, hvG⟩, hv⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hne)
  exact h (hasEigenvalue_of_isGeneralizedEigenvector T
    ⟨fun h0 => hv (Subtype.ext h0), hvG⟩)

/-! 8.24 Example: {lit}`T(z₁, z₂, z₃) = (6z₁ + 3z₂ + 4z₃, 6z₂ + 2z₃, 7z₃)` on
{lit}`ℂ³` has eigenvalues {lit}`6` and {lit}`7`, with
{lit}`G(6, T) = span((1,0,0), (0,1,0))` and {lit}`G(7, T) = span((10,2,1))`, so
the multiplicities are {lit}`2` and {lit}`1`. -/

def T_8_24 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![6 * v 0 + 3 * v 1 + 4 * v 2, 6 * v 1 + 2 * v 2, 7 * v 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

/-- The matrix of {name}`T_8_24` in the standard basis of {lit}`ℂ³`. -/
theorem toMatrix_T_8_24 :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) T_8_24 =
      !![6, 3, 4; 0, 6, 2; 0, 0, 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T_8_24]

theorem eigenvalues_T_8_24 : eigenvalues T_8_24 = {6, 7} := by
  ext γ
  rw [mem_eigenvalues, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨v, hv, hTv⟩ := Module.End.hasEigenvalue_iff_exists.mp h
    have h0 := congrFun hTv 0
    have h1 := congrFun hTv 1
    have h2 := congrFun hTv 2
    simp [T_8_24] at h0 h1 h2
    by_cases hv2 : v 2 = 0
    · by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0' => hv (by funext i; fin_cases i <;> simp [*])
        left
        exact (mul_right_cancel₀ hv0
          (show (6 : ℂ) * v 0 = γ * v 0 by linear_combination h0 - 3 * hv1 - 4 * hv2)).symm
      · left
        exact (mul_right_cancel₀ hv1
          (show (6 : ℂ) * v 1 = γ * v 1 by linear_combination h1 - 2 * hv2)).symm
    · right
      exact (h2.resolve_right hv2).symm
  · rintro (rfl | rfl)
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, 0, 0])
      refine ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        funext i; fin_cases i <;> simp [T_8_24]
      · intro h; have := congrFun h 0; simp at this
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![10, 2, 1])
      refine ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        funext i; fin_cases i <;> simp [T_8_24] <;> ring
      · intro h; have := congrFun h 2; simp at this

theorem T_8_24_sub6_cube (z : Fin 3 → ℂ) :
    ((T_8_24 - (6:ℂ) • (1 : Module.End ℂ (Fin 3 → ℂ))) ^ 3) z
      = ![10 * z 2, 2 * z 2, z 2] := by
  funext i
  fin_cases i <;>
    simp [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul,
      T_8_24] <;>
    ring

theorem T_8_24_sub7_cube (z : Fin 3 → ℂ) :
    ((T_8_24 - (7:ℂ) • (1 : Module.End ℂ (Fin 3 → ℂ))) ^ 3) z
      = ![-z 0 + 9 * z 1 - 8 * z 2, -z 1 + 2 * z 2, 0] := by
  funext i
  fin_cases i <;>
    simp [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul,
      T_8_24] <;>
    ring

/-- 8.24: {lit}`G(6, T) = span((1,0,0), (0,1,0))` and
{lit}`G(7, T) = span((10,2,1))`, computed from 8.20. -/
theorem maxGenEigenspace_T_8_24 :
    maxGenEigenspace T_8_24 6 = Submodule.span ℂ {![1, 0, 0], ![0, 1, 0]} ∧
      maxGenEigenspace T_8_24 7 = Submodule.span ℂ {![10, 2, 1]} := by
  constructor
  · ext z
    rw [maxGenEigenspace_eq_ker_pow_finrank, LinearMap.mem_ker, Module.finrank_fin_fun,
      T_8_24_sub6_cube, Submodule.mem_span_pair]
    constructor
    · intro h
      have h2 := congrFun h 2
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Pi.zero_apply] at h2
      exact ⟨z 0, z 1, by funext i; fin_cases i <;> simp [h2]⟩
    · rintro ⟨a, b, rfl⟩
      funext i; fin_cases i <;> simp
  · ext z
    rw [maxGenEigenspace_eq_ker_pow_finrank, LinearMap.mem_ker, Module.finrank_fin_fun,
      T_8_24_sub7_cube, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply] at h0 h1
      refine ⟨z 2, ?_⟩
      funext i; fin_cases i <;> simp
      · linear_combination h0 + 9 * h1
      · linear_combination h1
    · rintro ⟨a, rfl⟩
      funext i; fin_cases i <;> simp <;> ring

/-- 8.24: the multiplicities of {lit}`6` and {lit}`7` are {lit}`2` and {lit}`1`. -/
theorem multiplicity_T_8_24 : multiplicity T_8_24 6 = 2 ∧ multiplicity T_8_24 7 = 1 := by
  obtain ⟨h6, h7⟩ := maxGenEigenspace_T_8_24
  constructor
  · have hli : LinearIndependent ℂ ![(![1, 0, 0] : Fin 3 → ℂ), ![0, 1, 0]] := by
      rw [LinearIndependent.pair_iff]
      refine fun s t hst => ⟨?_, ?_⟩
      · have := congrFun hst 0; simpa using this
      · have := congrFun hst 1; simpa using this
    have hrange : ({![1, 0, 0], ![0, 1, 0]} : Set (Fin 3 → ℂ)) =
        Set.range ![(![1, 0, 0] : Fin 3 → ℂ), ![0, 1, 0]] := by
      ext x; simp [or_comm]
    rw [multiplicity, h6, hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [multiplicity, h7, finrank_span_singleton (by intro h; have := congrFun h 2; simp at this)]

/-! 8.25 The sum of the multiplicities equals {lit}`dim V` ({lit}`F = ℂ`), by the
generalized eigenspace decomposition (8.22) and the dimension of a direct sum
(3.94). -/

theorem sum_multiplicity_eq_finrank {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) :
    ∑ μ ∈ eigenvalues T, multiplicity T μ = finrank ℂ V := by
  classical
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun μ : eigenvalues T => maxGenEigenspace T μ)
    (isInternal_maxGenEigenspace T)),
    Module.finrank_directSum, ← Finset.sum_coe_sort]
  rfl

/-! # The Characteristic Polynomial -/

/-! 8.26 Definition: characteristic polynomial, {lit}`(z − λ₁)^{d₁} ⋯ (z − λₘ)^{dₘ}`
over the distinct eigenvalues with their multiplicities ({lit}`F = ℂ`). It agrees
with the determinant definition by 9.62. -/

noncomputable def charpoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) : Polynomial ℂ :=
  ∏ μ ∈ eigenvalues T, (X - C μ) ^ multiplicity T μ

/-- 8.27 Example: the characteristic polynomial of {name}`T_8_24` is
{lit}`(z − 6)²(z − 7)`. -/
theorem charpoly_T_8_24 : charpoly T_8_24 = (X - C 6) ^ 2 * (X - C 7) := by
  obtain ⟨h6, h7⟩ := multiplicity_T_8_24
  rw [charpoly, eigenvalues_T_8_24, Finset.prod_pair (by norm_num), h6, h7, pow_one]

/-! 8.28 Degree and zeros of characteristic polynomial: (a) its degree is
{lit}`dim V` (by 8.25); (b) its zeros are the eigenvalues (by definition). -/

theorem charpoly_natDegree {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : (charpoly T).natDegree = finrank ℂ V := by
  rw [charpoly, Polynomial.natDegree_prod _ _
    (fun μ _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero μ))]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact sum_multiplicity_eq_finrank T

theorem isRoot_charpoly_iff_hasEigenvalue {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) (μ : ℂ) :
    (charpoly T).IsRoot μ ↔ HasEigenvalue T μ := by
  rw [charpoly, Polynomial.isRoot_prod]
  constructor
  · rintro ⟨γ, hγ, hroot⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, pow_eq_zero_iff', sub_eq_zero] at hroot
    rw [hroot.1]
    exact (mem_eigenvalues T γ).mp hγ
  · intro h
    refine ⟨μ, (mem_eigenvalues T μ).mpr h, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, pow_eq_zero_iff', true_and]
    exact (multiplicity_pos T h).ne'

/-! 8.29 Cayley–Hamilton theorem: if {lit}`q` is the characteristic polynomial of
{lit}`T` then {lit}`q(T) = 0`. Axler: {lit}`(T − λₖI)^{dₖ}` vanishes on
{lit}`G(λₖ, T)` by 8.16 (the restriction is nilpotent, 8.22(b)); the factors of
{lit}`q(T)` commute, so {lit}`q(T)` vanishes on each {lit}`G(λₖ, T)`, hence on
{lit}`V` by 8.22(c). -/

@[avoiding LinearMap.aeval_self_charpoly, Matrix.aeval_self_charpoly]
theorem aeval_self_charpoly {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : aeval T (charpoly T) = 0 := by
  classical
  have hker : ∀ μ : eigenvalues T, maxGenEigenspace T μ ≤ ker (aeval T (charpoly T)) := by
    rintro ⟨μ, hμ⟩ u hu
    rw [LinearMap.mem_ker, charpoly, ← Finset.prod_erase_mul _ _ hμ, map_mul,
      Module.End.mul_apply]
    have hN := LADR.Section_8A.pow_finrank_eq_zero_of_isNilpotent _
      (isNilpotent_restrict_sub_smul T μ)
    have hu' : ((T - μ • (1 : Module.End ℂ V)) ^ multiplicity T μ) u = 0 := by
      have h := congrArg (fun f => ((f ⟨u, hu⟩ : maxGenEigenspace T μ) : V)) hN
      rw [restrict_pow_coe, LinearMap.zero_apply, Submodule.coe_zero] at h
      exact h
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, hu', map_zero]
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← iSup_maxGenEigenspace_eq_top T]
  exact iSup_le hker

/-! 8.30 The characteristic polynomial is a polynomial multiple of the minimal
polynomial, by 8.29 and 5.29. -/

theorem minpoly_dvd_charpoly {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : minpoly ℂ T ∣ charpoly T :=
  (aeval_eq_zero_iff_minpoly_dvd T _).mp (aeval_self_charpoly T)

/-! 8.31 Multiplicity of an eigenvalue equals the number of times it appears on
the diagonal of an upper-triangular matrix of {lit}`T`. -/

/-- 8.32, the first step of Axler's proof of 8.31: if {lit}`ℳ(S)` is upper
triangular, the {lit}`Svₖ` with nonzero diagonal entry are linearly independent
(linear dependence lemma), so {lit}`dim null S` is at most the number of zeros on
the diagonal. -/
theorem finrank_ker_le_card_diag_eq_zero [Finite F V] [DecidableEq F] {n : ℕ} {v : Fin n → V}
    (hv : IsBasis F v) (S : V →ₗ[F] V) (hA : IsUpperTriangular (matrixOf hv hv S)) :
    finrank F (ker S) ≤ (Finset.univ.filter fun k => matrixOf hv hv S k k = 0).card := by
  classical
  let K := {k : Fin n // matrixOf hv hv S k k ≠ 0}
  have hli : LinearIndependent F (fun k : K => S (v k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨j0, hj0⟩ := hne
    set s := Finset.univ.filter (fun k : K => g k ≠ 0) with hs
    have hsne : s.Nonempty := ⟨j0, by simp [hs, hj0]⟩
    set i0 := s.max' hsne with hi0
    have hgi0 : g i0 ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hsne)).2
    have hcoord := congrArg (fun x => hv.toModuleBasis.repr x (i0 : Fin n)) hg
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i0] at hcoord
    · rw [← matrixOf_apply hv hv S] at hcoord
      exact mul_ne_zero hgi0 i0.2 hcoord
    · intro k _ hk
      by_cases hgk : g k = 0
      · rw [hgk, zero_mul]
      · have hle : k ≤ i0 := s.le_max' k (by simp [hs, hgk])
        have hlt : (k : Fin n) < i0 :=
          lt_of_le_of_ne hle (Subtype.coe_injective.ne hk)
        rw [← matrixOf_apply hv hv S, hA _ _ hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : Fintype.card K ≤ finrank F (range S) := by
    have hli' : LinearIndependent F
        (fun k : K => (⟨S (v k), LinearMap.mem_range_self S _⟩ : range S)) :=
      LinearIndependent.of_comp (range S).subtype hli
    exact hli'.fintype_card_le_finrank
  have hrn := LADR.Section_3B.finrank_ker_add_finrank_range S
  have hn := LADR.Section_2C.isBasis_card_eq_finrank v hv
  have hK : (Finset.univ.filter fun k => matrixOf hv hv S k k = 0).card +
      Fintype.card K = n := by
    rw [Fintype.card_subtype, Finset.card_filter_add_card_filter_not,
      Finset.card_univ, Fintype.card_fin]
  omega

/-- The matrix of {lit}`(T − λI)ᵏ` is {lit}`(A − λI)ᵏ`; it is upper triangular
with diagonal {lit}`(Aⱼⱼ − λ)ᵏ` (Exercise 5C.2). -/
theorem matrixOf_sub_smul_pow {n : ℕ} {v : Fin n → V} (hv : IsBasis F v)
    (T : V →ₗ[F] V) (hA : IsUpperTriangular (matrixOf hv hv T)) (γ : F) (k : ℕ) :
    IsUpperTriangular (matrixOf hv hv ((T - γ • (1 : Module.End F V)) ^ k)) ∧
      ∀ j, matrixOf hv hv ((T - γ • (1 : Module.End F V)) ^ k) j j =
        (matrixOf hv hv T j j - γ) ^ k := by
  classical
  have hsub : matrixOf hv hv (T - γ • (1 : Module.End F V)) = matrixOf hv hv T - γ • 1 := by
    simp only [matrixOf, map_sub, map_smul, Module.End.one_eq_id, LinearMap.toMatrix_id]
  set B := matrixOf hv hv T - γ • (1 : Matrix (Fin n) (Fin n) F) with hB
  have hBut : IsUpperTriangular B := by
    intro i j h
    rw [hB, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h.ne', smul_zero, sub_zero]
    exact hA i j h
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id]
    simp only [matrixOf, LinearMap.toMatrix_id, pow_zero]
    exact ⟨fun i j h => Matrix.one_apply_ne h.ne', fun j => Matrix.one_apply_eq j⟩
  | succ k ih =>
    have hmul : matrixOf hv hv ((T - γ • (1 : Module.End F V)) ^ (k + 1)) =
        matrixOf hv hv ((T - γ • (1 : Module.End F V)) ^ k) * B := by
      rw [pow_succ, Module.End.mul_eq_comp, LADR.Section_3C.matrixOf_comp hv hv hv, hsub]
    rw [hmul]
    obtain ⟨h1, h2⟩ := LADR.Section_5C.exercise_5C_2b _ B ih.1 hBut
    refine ⟨h1, fun j => ?_⟩
    rw [h2, ih.2, hB, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, pow_succ]

@[avoiding Matrix.charpoly_of_isUpperTriangular, LinearMap.finrank_maxGenEigenspace_eq]
theorem multiplicity_eq_diagonal_count {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) {n : ℕ} {v : Fin n → V} (hv : IsBasis ℂ v)
    (hA : IsUpperTriangular (matrixOf hv hv T)) (μ : ℂ) :
    multiplicity T μ = (Finset.univ.filter fun k => matrixOf hv hv T k k = μ).card := by
  classical
  set A := matrixOf hv hv T with hAdef
  set d : ℂ → ℕ := fun γ => (Finset.univ.filter fun k => A k k = γ).card with hd
  have hn := LADR.Section_2C.isBasis_card_eq_finrank v hv
  -- 8.34: {lit}`m_λ ≤ d_λ`, applying 8.32 to {lit}`(T − λI)ⁿ` (8.33)
  have hle : ∀ γ : ℂ, multiplicity T γ ≤ d γ := by
    intro γ
    obtain ⟨hut, hdiag⟩ := matrixOf_sub_smul_pow hv T hA γ (finrank ℂ V)
    rw [multiplicity_eq_finrank_ker_pow]
    refine (finrank_ker_le_card_diag_eq_zero hv
      ((T - γ • (1 : Module.End ℂ V)) ^ finrank ℂ V) hut).trans (le_of_eq ?_)
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    rw [hdiag, pow_eq_zero_iff (by rw [← hn]; exact (Fin.pos k).ne'), sub_eq_zero]
  -- every diagonal entry is an eigenvalue (5.41)
  have hdiag_eig : ∀ k ∈ (Finset.univ : Finset (Fin n)), A k k ∈ eigenvalues T := fun k _ =>
    (mem_eigenvalues T _).mpr
      ((LADR.Section_5C.isEigenvalue_iff_diag hv T hA _).mpr ⟨k, rfl⟩)
  -- both sums over the eigenvalues equal {lit}`n` (8.25 and the length of the diagonal)
  have hsum_d : ∑ γ ∈ eigenvalues T, d γ = n := by
    rw [← Finset.card_eq_sum_card_fiberwise hdiag_eig, Finset.card_univ, Fintype.card_fin]
  have hsum_m : ∑ γ ∈ eigenvalues T, multiplicity T γ = n := by
    rw [sum_multiplicity_eq_finrank, hn]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun γ _ => hle γ)).mp (hsum_m.trans hsum_d.symm)
  by_cases hμ : μ ∈ eigenvalues T
  · exact heq μ hμ
  · rw [multiplicity_eq_zero T (fun h => hμ ((mem_eigenvalues T μ).mpr h))]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    exact hμ (hk ▸ hdiag_eig k (Finset.mem_univ k))

/-! # Block Diagonal Matrices -/

/-! 8.35 Definition: block diagonal matrix — square blocks {lit}`A₁, …, Aₘ` along
the diagonal and zeros elsewhere; mathlib's {name}`Matrix.blockDiagonal'`. -/

/-! 8.36 Example: a {lit}`5`-by-{lit}`5` block diagonal matrix with blocks
{lit}`(4)`, {lit}`[[2,−3],[0,2]]`, {lit}`[[1,7],[0,1]]`. This is a picture of the
shape defined in 8.35, with no propositional content of its own. -/

/-- 8.37, one block: {lit}`T|_{G(λ,T)}` has an upper-triangular matrix with
{lit}`λ` on the diagonal, with respect to a basis putting the nilpotent
{lit}`(T − λI)|_{G(λ,T)}` in the form of 8.18(c). -/
theorem exists_upperTriangular_restrict_maxGenEigenspace [Finite F V] (T : V →ₗ[F] V)
    (μ : F) :
    ∃ (n : ℕ) (e : Fin n → maxGenEigenspace T μ) (he : IsBasis F e),
      IsUpperTriangular (matrixOf he he (invariantUnder_maxGenEigenspace T μ).restrict) ∧
      ∀ k, matrixOf he he (invariantUnder_maxGenEigenspace T μ).restrict k k = μ := by
  classical
  set N := (invariantUnder_sub_smul T μ).restrict with hNdef
  have hNnil : IsNilpotent N := isNilpotent_restrict_sub_smul T μ
  set R := (invariantUnder_maxGenEigenspace T μ).restrict with hR
  have hvec : ∀ x : maxGenEigenspace T μ, R x = N x + μ • x := by
    intro x
    apply Subtype.ext
    show T (x : V) = (T (x : V) - (μ • (1 : Module.End F V)) (x : V)) + μ • (x : V)
    rw [LinearMap.smul_apply, Module.End.one_apply, sub_add_cancel]
  by_cases hnt : Nontrivial (maxGenEigenspace T μ)
  · obtain ⟨n, e, he, hUT, hdiag⟩ := exists_strictUpperTriangular_of_nilpotent N hNnil
    refine ⟨n, e, he, ?_, fun k => ?_⟩
    · intro i j hji
      rw [matrixOf_apply, hvec (e j)]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply]
      have hN0 : he.toModuleBasis.repr (N (e j)) i = 0 := by
        rw [← matrixOf_apply]; exact hUT i j hji
      have he0 : he.toModuleBasis.repr (e j) i = 0 := by
        rw [← IsBasis.toModuleBasis_apply he j, he.toModuleBasis.repr_self_apply,
          ite_eq_right (ne_of_lt hji)]
      rw [hN0, he0, smul_zero, add_zero]
    · rw [matrixOf_apply, hvec (e k)]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply]
      have hN0 : he.toModuleBasis.repr (N (e k)) k = 0 := by
        rw [← matrixOf_apply]; exact hdiag k
      have he1 : he.toModuleBasis.repr (e k) k = 1 := by
        rw [← IsBasis.toModuleBasis_apply he k, he.toModuleBasis.repr_self_apply,
          ite_eq_left rfl]
      rw [hN0, he1, smul_eq_mul, mul_one, zero_add]
  · have : Subsingleton (maxGenEigenspace T μ) := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨0, Fin.elim0, ⟨linearIndependent_empty_type, ?_⟩, fun i j _ => i.elim0,
      fun k => k.elim0⟩
    show Submodule.span F (Set.range (Fin.elim0 : Fin 0 → maxGenEigenspace T μ)) = ⊤
    rw [Set.range_eq_empty, Submodule.span_empty, eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- 8.37 Block diagonal matrix with upper-triangular blocks ({lit}`F = ℂ`): with
respect to the basis obtained by putting together bases of the
{lit}`G(λₖ, T)` as above (8.22), {lit}`T` has a block diagonal matrix whose block
for {lit}`λₖ` is {lit}`dₖ`-by-{lit}`dₖ` upper triangular with {lit}`λₖ` on the
diagonal. -/
theorem exists_basis_blockDiagonal {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) :
    ∃ (d : eigenvalues T → ℕ) (b : Module.Basis (Σ μ : eigenvalues T, Fin (d μ)) ℂ V)
      (A : ∀ μ : eigenvalues T, Matrix (Fin (d μ)) (Fin (d μ)) ℂ),
      LinearMap.toMatrix b b T = Matrix.blockDiagonal' A ∧
        ∀ μ, d μ = multiplicity T μ ∧ IsUpperTriangular (A μ) ∧ ∀ k, A μ k k = μ := by
  classical
  choose d e he hUT hdiag using fun μ : eigenvalues T =>
    exists_upperTriangular_restrict_maxGenEigenspace T (μ : ℂ)
  have hInt := isInternal_maxGenEigenspace T
  refine ⟨d, hInt.collectedBasis fun μ => (he μ).toModuleBasis,
    fun μ => matrixOf (he μ) (he μ) (invariantUnder_maxGenEigenspace T μ).restrict, ?_,
    fun μ => ⟨LADR.Section_2C.isBasis_card_eq_finrank _ (he μ), hUT μ, hdiag μ⟩⟩
  exact LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hInt hInt _ _
    (fun μ => invariantUnder_maxGenEigenspace T μ)

/-! 8.38 Example: for the operator of 8.24 and the basis
{lit}`(1,0,0), (0,1,0), (10,2,1)` of generalized eigenvectors, {lit}`T` has the
block diagonal matrix with blocks {lit}`[[6,3],[0,6]]` and {lit}`(7)`. -/

/-- The basis of generalized eigenvectors of {name}`T_8_24` used in 8.38. -/
def basisVec_8_38 : Fin 3 → (Fin 3 → ℂ) := ![![1, 0, 0], ![0, 1, 0], ![10, 2, 1]]

theorem isBasis_basisVec_8_38 : IsBasis ℂ basisVec_8_38 := by
  refine LADR.Section_2C.isBasis_of_linearIndependent_of_card_eq _ ?_ (by simp)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [basisVec_8_38, Fin.sum_univ_three] at h0 h1 h2
  fin_cases i <;> simp_all

/-- Reading off a coordinate of {name}`isBasis_basisVec_8_38`. -/
theorem repr_basisVec_8_38 (x : Fin 3 → ℂ) (c : Fin 3 → ℂ)
    (hx : x = ∑ i, c i • basisVec_8_38 i) (j : Fin 3) :
    isBasis_basisVec_8_38.toModuleBasis.repr x j = c j := by
  have hb : ∀ i, basisVec_8_38 i = isBasis_basisVec_8_38.toModuleBasis i := fun i =>
    (IsBasis.toModuleBasis_apply isBasis_basisVec_8_38 i).symm
  subst hx
  simp only [hb, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, Finset.sum_apply', mul_ite, mul_one, mul_zero]
  simp [eq_comm]

/-- 8.38 Example: the matrix of {name}`T_8_24` with respect to
{name}`basisVec_8_38`. -/
theorem matrixOf_T_8_24 :
    matrixOf isBasis_basisVec_8_38 isBasis_basisVec_8_38 T_8_24 =
      !![6, 3, 0; 0, 6, 0; 0, 0, 7] := by
  ext j k
  rw [matrixOf_apply]
  fin_cases k
  · rw [repr_basisVec_8_38 _ ![6, 0, 0]
      (by funext i; fin_cases i <;> simp [T_8_24, basisVec_8_38, Fin.sum_univ_three])]
    fin_cases j <;> simp
  · rw [repr_basisVec_8_38 _ ![3, 6, 0]
      (by funext i; fin_cases i <;> simp [T_8_24, basisVec_8_38, Fin.sum_univ_three])]
    fin_cases j <;> simp
  · rw [repr_basisVec_8_38 _ ![0, 0, 7]
      (by funext i; fin_cases i <;> simp [T_8_24, basisVec_8_38, Fin.sum_univ_three] <;> ring)]
    fin_cases j <;> simp

/-! # Exercises -/

/-- 8B.1 {lit}`T(w, z) = (−z, w)` on {lit}`ℂ²`: find the generalized
eigenspaces of the distinct eigenvalues. -/
def T_ex_8B_1 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![-v 1, v 0]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The generalized eigenspaces of {lit}`T_ex_8B_1`, indexed by eigenvalue — to
be determined. -/
noncomputable def genEigenspaces_8B_1 : ℂ → Submodule ℂ (Fin 2 → ℂ) := sorry

theorem exercise_8B_1 (μ : ℂ) (hμ : HasEigenvalue T_ex_8B_1 μ) :
    maxGenEigenspace T_ex_8B_1 μ = genEigenspaces_8B_1 μ := by
  sorry

/-- 8B.2 If {lit}`T` is invertible and {lit}`λ ≠ 0`, then
{lit}`G(λ, T) = G(1/λ, T⁻¹)`. -/
theorem exercise_8B_2 (T : V →ₗ[F] V) (hT : IsUnit T) (γ : F) (hγ : γ ≠ 0) :
    maxGenEigenspace T γ = maxGenEigenspace (Ring.inverse T) γ⁻¹ := by
  sorry

/-- 8B.3 {lit}`T` and {lit}`S⁻¹TS` have the same eigenvalues with the same
multiplicities. -/
theorem exercise_8B_3 [Finite F V] (T S : V →ₗ[F] V) (hS : IsUnit S) (γ : F) :
    (HasEigenvalue T γ ↔ HasEigenvalue (Ring.inverse S * T * S) γ) ∧
      multiplicity T γ = multiplicity (Ring.inverse S * T * S) γ := by
  sorry

/-- 8B.4 If {lit}`dim V ≥ 2` and {lit}`null T^{dim V - 2} ≠ null T^{dim V - 1}`,
then {lit}`T` has at most two distinct eigenvalues. -/
theorem exercise_8B_4 [Finite F V] (T : V →ₗ[F] V) (hdim : 2 ≤ finrank F V)
    (h : ker (T ^ (finrank F V - 2)) ≠ ker (T ^ (finrank F V - 1))) :
    (eigenvalues T).card ≤ 2 := by
  sorry

/-- 8B.5 If {lit}`3` and {lit}`8` are eigenvalues of {lit}`T` and
{lit}`n = dim V`, then {lit}`V = null T^{n-2} ⊕ range T^{n-2}`. -/
theorem exercise_8B_5 [CharZero F] [Finite F V] (T : V →ₗ[F] V) (h3 : HasEigenvalue T 3)
    (h8 : HasEigenvalue T 8) :
    IsCompl (ker (T ^ (finrank F V - 2))) (range (T ^ (finrank F V - 2))) := by
  sorry

/-- 8B.6 The exponent of {lit}`z − λ` in the minimal polynomial of {lit}`T` is the
smallest {lit}`m > 0` such that {lit}`(T − λI)^m = 0` on {lit}`G(λ, T)`. -/
theorem exercise_8B_6 [Finite F V] (T : V →ₗ[F] V) (γ : F) (hγ : HasEigenvalue T γ)
    (m : ℕ) (hm : 0 < m) :
    (minpoly F T).rootMultiplicity γ = m ↔
      (∀ v ∈ maxGenEigenspace T γ, ((T - γ • (1 : Module.End F V)) ^ m) v = 0) ∧
        ∀ k, 0 < k → (∀ v ∈ maxGenEigenspace T γ,
          ((T - γ • (1 : Module.End F V)) ^ k) v = 0) → m ≤ k := by
  sorry

/-- 8B.7 If {lit}`λ` has multiplicity {lit}`d`, then
{lit}`G(λ, T) = null(T − λI)^d`. -/
theorem exercise_8B_7 [Finite F V] (T : V →ₗ[F] V) (γ : F) (hγ : HasEigenvalue T γ) :
    maxGenEigenspace T γ =
      ker ((T - γ • (1 : Module.End F V)) ^ multiplicity T γ) := by
  sorry

/-- 8B.8 ({lit}`F = ℝ`; the case {lit}`F = ℂ` is 5.27(b) with 8.22)
{lit}`V = G(λ₁, T) ⊕ ⋯ ⊕ G(λₘ, T)` iff the minimal polynomial of {lit}`T` is a
product of linear factors. -/
theorem exercise_8B_8 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) :
    (⨆ μ : eigenvalues T, maxGenEigenspace T μ) = ⊤ ↔
      ∃ (k : eigenvalues T → ℕ), (∀ μ, 0 < k μ) ∧
        minpoly ℝ T = ∏ μ : eigenvalues T, (X - C (μ : ℝ)) ^ (k μ) := by
  sorry

/-- 8B.9 ({lit}`F = ℂ`) {lit}`T = D + N` with {lit}`D` diagonalizable,
{lit}`N` nilpotent, and {lit}`DN = ND`. -/
theorem exercise_8B_9 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) :
    ∃ D N : V →ₗ[ℂ] V, T = D + N ∧ IsDiagonalizable D ∧ IsNilpotent N ∧ Commute D N := by
  sorry

/-- 8B.10 On a complex inner product space, {lit}`∑ |λₖ|² ≤ ∑ ‖T eₖ‖²`, where the
{lit}`λₖ` are the eigenvalues repeated according to multiplicity (the roots of the
characteristic polynomial) and {lit}`e` is an orthonormal basis. -/
theorem exercise_8B_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (e : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    ((charpoly T).roots.map (fun μ => ‖μ‖ ^ 2)).sum ≤ ∑ i, ‖T (e i)‖ ^ 2 := by
  sorry

/-- The operator of 8B.11 — to be found. -/
noncomputable def T_8B_11 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := sorry

/-- 8B.11 An operator on {lit}`ℂ⁴` whose characteristic polynomial is
{lit}`(z − 7)²(z − 8)²`. -/
theorem exercise_8B_11 : charpoly T_8B_11 = (X - C 7) ^ 2 * (X - C 8) ^ 2 := by
  sorry

/-- The operator of 8B.12 — to be found. -/
noncomputable def T_8B_12 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := sorry

/-- 8B.12 Characteristic polynomial {lit}`(z − 1)(z − 5)³`, minimal polynomial
{lit}`(z − 1)(z − 5)²`. -/
theorem exercise_8B_12 :
    charpoly T_8B_12 = (X - C 1) * (X - C 5) ^ 3 ∧
      minpoly ℂ T_8B_12 = (X - C 1) * (X - C 5) ^ 2 := by
  sorry

/-- The operator of 8B.13 — to be found. -/
noncomputable def T_8B_13 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := sorry

/-- 8B.13 Characteristic and minimal polynomials both {lit}`z(z − 1)²(z − 3)`. -/
theorem exercise_8B_13 :
    charpoly T_8B_13 = X * (X - C 1) ^ 2 * (X - C 3) ∧
      minpoly ℂ T_8B_13 = X * (X - C 1) ^ 2 * (X - C 3) := by
  sorry

/-- The operator of 8B.14 — to be found. -/
noncomputable def T_8B_14 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := sorry

/-- 8B.14 Characteristic polynomial {lit}`z(z − 1)²(z − 3)`, minimal polynomial
{lit}`z(z − 1)(z − 3)`. -/
theorem exercise_8B_14 :
    charpoly T_8B_14 = X * (X - C 1) ^ 2 * (X - C 3) ∧
      minpoly ℂ T_8B_14 = X * (X - C 1) * (X - C 3) := by
  sorry

/-- 8B.15 {lit}`T(z₁, z₂, z₃, z₄) = (0, z₁, z₂, z₃)` on {lit}`ℂ⁴`: find the
characteristic and minimal polynomials. -/
def T_ex_8B_15 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v := ![0, v 0, v 1, v 2]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The characteristic polynomial of {lit}`T_ex_8B_15` — to be determined. -/
noncomputable def charpoly_8B_15 : Polynomial ℂ := sorry

/-- The minimal polynomial of {lit}`T_ex_8B_15` — to be determined. -/
noncomputable def minpoly_8B_15 : Polynomial ℂ := sorry

theorem exercise_8B_15 :
    charpoly T_ex_8B_15 = charpoly_8B_15 ∧
      minpoly ℂ T_ex_8B_15 = minpoly_8B_15 := by
  sorry

/-- 8B.16 {lit}`T(z₁, …, z₆) = (0, z₁, z₂, 0, z₄, 0)` on {lit}`ℂ⁶`: find the
characteristic and minimal polynomials. -/
def T_ex_8B_16 : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v := ![0, v 0, v 1, 0, v 3, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The characteristic polynomial of {lit}`T_ex_8B_16` — to be determined. -/
noncomputable def charpoly_8B_16 : Polynomial ℂ := sorry

/-- The minimal polynomial of {lit}`T_ex_8B_16` — to be determined. -/
noncomputable def minpoly_8B_16 : Polynomial ℂ := sorry

theorem exercise_8B_16 :
    charpoly T_ex_8B_16 = charpoly_8B_16 ∧
      minpoly ℂ T_ex_8B_16 = minpoly_8B_16 := by
  sorry

/-- 8B.17 ({lit}`F = ℂ`) If {lit}`P² = P` then the characteristic polynomial of
{lit}`P` is {lit}`zᵐ(z − 1)ⁿ` with {lit}`m = dim null P` and
{lit}`n = dim range P`. -/
theorem exercise_8B_17 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (P : V →ₗ[ℂ] V) (hP : P * P = P) :
    charpoly P = X ^ (finrank ℂ (ker P)) * (X - C 1) ^ (finrank ℂ (range P)) := by
  sorry

/-- 8B.18 For an eigenvalue {lit}`λ` of {lit}`T`, (a) the exponent of {lit}`z − λ`
in the minimal polynomial equals (c) the smallest {lit}`m` with
{lit}`null(T − λI)^m = null(T − λI)^{m+1}` and (d) the smallest {lit}`m` with
{lit}`range(T − λI)^m = range(T − λI)^{m+1}`. Number (b) is Exercise 8B.6. -/
theorem exercise_8B_18 [Finite F V] (T : V →ₗ[F] V) (γ : F) (hγ : HasEigenvalue T γ)
    (m : ℕ) (hm : 0 < m) :
    (minpoly F T).rootMultiplicity γ = m ↔
      (ker ((T - γ • (1 : Module.End F V)) ^ m) =
          ker ((T - γ • (1 : Module.End F V)) ^ (m + 1)) ∧
        (∀ k, 0 < k → k < m → ker ((T - γ • (1 : Module.End F V)) ^ k) ≠
          ker ((T - γ • (1 : Module.End F V)) ^ (k + 1))) ∧
        range ((T - γ • (1 : Module.End F V)) ^ m) =
          range ((T - γ • (1 : Module.End F V)) ^ (m + 1)) ∧
        (∀ k, 0 < k → k < m → range ((T - γ • (1 : Module.End F V)) ^ k) ≠
          range ((T - γ • (1 : Module.End F V)) ^ (k + 1)))) := by
  sorry

/-- 8B.19 For a unitary {lit}`S` over {lit}`ℂ`, the constant term of the
characteristic polynomial has absolute value 1. -/
theorem exercise_8B_19 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →ₗ[ℂ] E) (hS : S ∈ unitary (E →ₗ[ℂ] E)) :
    ‖(charpoly S).coeff 0‖ = 1 := by
  sorry

/-- 8B.20 If {lit}`V = V₁ ⊕ ⋯ ⊕ Vₘ` with each {lit}`Vₖ` nonzero and invariant
under {lit}`T`, then {lit}`charpoly T = ∏ charpoly (T|Vₖ)`. -/
theorem exercise_8B_20 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) {m : ℕ} (Vs : Fin m → Submodule ℂ V)
    (hne : ∀ k, Vs k ≠ ⊥) (hindep : iSupIndep Vs) (hsup : ⨆ k, Vs k = ⊤)
    (hinv : ∀ k, InvariantUnder T (Vs k)) :
    charpoly T = ∏ k, charpoly (hinv k).restrict := by
  sorry

/-- 8B.21 If {lit}`p, q ∈ 𝒫(ℂ)` are monic with the same zeros and {lit}`q` is a
polynomial multiple of {lit}`p`, then some operator on {lit}`ℂ^{deg q}` has
characteristic polynomial {lit}`q` and minimal polynomial {lit}`p`. -/
theorem exercise_8B_21 (p q : Polynomial ℂ) (hp : p.Monic) (hq : q.Monic)
    (hzeros : p.roots.toFinset = q.roots.toFinset) (hdvd : p ∣ q) :
    ∃ T : (Fin q.natDegree → ℂ) →ₗ[ℂ] (Fin q.natDegree → ℂ),
      charpoly T = q ∧ minpoly ℂ T = p := by
  sorry

/-- 8B.22 If {lit}`Aₖ` and {lit}`Bₖ` are square of the same size for each
{lit}`k`, the product of the block diagonal matrices is the block diagonal matrix
of the {lit}`AₖBₖ`. -/
theorem exercise_8B_22 {m : ℕ} (d : Fin m → ℕ)
    (A B : ∀ k, Matrix (Fin (d k)) (Fin (d k)) F) :
    Matrix.blockDiagonal' A * Matrix.blockDiagonal' B =
      Matrix.blockDiagonal' (fun k => A k * B k) := by
  sorry

open LADR.Section_1B (Complexification exercise_1B_8) in
open LADR.Section_3B (complexification_map) in
/-- 8B.23 (a) For {lit}`F = ℝ` and {lit}`λ ∈ ℂ`, the complexification {lit}`T_ℂ`
(Exercise 3B.33) satisfies {lit}`u + iv ∈ G(λ, T_ℂ) ↔ u − iv ∈ G(λ̄, T_ℂ)`. In the
{lit}`V × V` model, {lit}`u + iv = (u, v)` and {lit}`u − iv = (u, −v)`. -/
theorem exercise_8B_23a {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) (μ : ℂ) (u v : V) :
    letI : Module ℂ (Complexification V) := exercise_1B_8 V
    ((u, v) ∈ maxGenEigenspace (complexification_map T) μ ↔
      (u, -v) ∈ maxGenEigenspace (complexification_map T) (starRingEnd ℂ μ)) := by
  sorry

open LADR.Section_1B (Complexification exercise_1B_8) in
open LADR.Section_3B (complexification_map) in
/-- 8B.23 (b) The multiplicity of {lit}`λ` as an eigenvalue of {lit}`T_ℂ` equals
that of {lit}`λ̄`. -/
theorem exercise_8B_23b {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) (μ : ℂ) :
    letI : Module ℂ (Complexification V) := exercise_1B_8 V
    multiplicity (complexification_map T) μ =
      multiplicity (complexification_map T) (starRingEnd ℂ μ) := by
  sorry

open LADR.Section_1B (Complexification exercise_1B_8) in
open LADR.Section_3B (complexification_map) in
/-- 8B.23 (c) If {lit}`dim V` is odd, then {lit}`T_ℂ` has a real eigenvalue. -/
theorem exercise_8B_23c {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) (hodd : Odd (finrank ℝ V)) :
    letI : Module ℂ (Complexification V) := exercise_1B_8 V
    ∃ γ : ℝ, HasEigenvalue (complexification_map T) (γ : ℂ) := by
  sorry

/-- 8B.23 (d) If {lit}`dim V` is odd, then {lit}`T` has an eigenvalue (an
alternative proof of 5.34). -/
theorem exercise_8B_23d {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V]
    (T : V →ₗ[ℝ] V) (hodd : Odd (finrank ℝ V)) :
    ∃ γ : ℝ, HasEigenvalue T γ := by
  sorry

end LADR.Section_8B
