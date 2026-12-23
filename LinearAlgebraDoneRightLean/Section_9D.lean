module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_2B
public import LinearAlgebraDoneRightLean.Section_2C
public import LinearAlgebraDoneRightLean.Section_3D
public import LinearAlgebraDoneRightLean.Section_3F
public import LinearAlgebraDoneRightLean.Section_7A
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 9D: Tensor Products
-/

@[expose] public section

namespace LADR.Section_9D

open LADR.Section_2B (IsBasis)
open Module (Finite finrank Dual)
open LADR.Section_3D (IsInvertible)
open scoped TensorProduct LADR InnerProductSpace ComplexConjugate

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]
  {W : Type*} [AddCommGroup W] [Module F W]
  {U : Type*} [AddCommGroup U] [Module F U]

/-! # Tensor Product of Two Vector Spaces -/

/-! 9.68 Definition: bilinear functional on {lit}`V × W`, the vector space {lit}`ℬ(V, W)`.

A bilinear functional is a function {lit}`β : V × W → F` that is linear in each slot
separately. As in mathlib the arguments are curried: it is an element of
{lit}`V →ₗ[F] W →ₗ[F] F`, sending {lit}`v` to the functional {lit}`w ↦ β(v, w)`. -/

example : Type _ := V →ₗ[F] W →ₗ[F] F

example : Module F (V →ₗ[F] W →ₗ[F] F) := inferInstance

/-! 9.69 Example: bilinear functionals. -/

/-- First bullet: for {lit}`φ ∈ V'` and {lit}`τ ∈ W'`, the map
{lit}`β(v, w) = φ(v)τ(w)` is a bilinear functional on {lit}`V × W`. -/
def bilin_9_69_a (φ : Dual F V) (τ : Dual F W) : V →ₗ[F] W →ₗ[F] F :=
  LinearMap.mk₂ F (fun v w => φ v * τ w)
    (fun v₁ v₂ w => by simp [map_add, add_mul])
    (fun c v w => by simp [map_smul, mul_assoc])
    (fun v w₁ w₂ => by simp [map_add, mul_add])
    (fun c v w => by simp [map_smul, mul_left_comm])

/-- Second bullet: for {lit}`v ∈ V` and {lit}`w ∈ W`, the map
{lit}`β(φ, τ) = φ(v)τ(w)` is a bilinear functional on {lit}`V' × W'`. -/
def bilin_9_69_b (v : V) (w : W) : Dual F V →ₗ[F] Dual F W →ₗ[F] F :=
  LinearMap.mk₂ F (fun φ τ => φ v * τ w)
    (fun φ₁ φ₂ τ => by simp [add_mul])
    (fun c φ τ => by simp [mul_assoc])
    (fun φ τ₁ τ₂ => by simp [mul_add])
    (fun c φ τ => by simp [mul_left_comm])

/-- Third bullet: {lit}`β(v, φ) = φ(v)` is a bilinear functional on {lit}`V × V'`,
mathlib's {name}`Module.Dual.eval`. -/
example : V →ₗ[F] Dual F V →ₗ[F] F := Module.Dual.eval F V

example (v : V) (φ : Dual F V) : Module.Dual.eval F V v φ = φ v := rfl

/-- Fourth bullet: for {lit}`φ ∈ V'`, the map {lit}`β(v, T) = φ(Tv)` is a bilinear
functional on {lit}`V × ℒ(V)`. -/
def bilin_9_69_d (φ : Dual F V) : V →ₗ[F] (V →ₗ[F] V) →ₗ[F] F :=
  LinearMap.mk₂ F (fun v T => φ (T v))
    (fun v₁ v₂ T => by simp)
    (fun c v T => by simp)
    (fun v T₁ T₂ => by simp)
    (fun c v T => by simp)

/-- Fifth bullet: {lit}`β(A, B) = tr(AB)` is a bilinear functional on
{lit}`Fᵐ'ⁿ × Fⁿ'ᵐ`. -/
def bilin_9_69_e (m n : ℕ) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin m) F →ₗ[F] F :=
  LinearMap.mk₂ F (fun A B => (A * B).trace)
    (fun A₁ A₂ B => by simp [Matrix.add_mul, Matrix.trace_add])
    (fun c A B => by simp [Matrix.smul_mul, Matrix.trace_smul])
    (fun A B₁ B₂ => by simp [Matrix.mul_add, Matrix.trace_add])
    (fun c A B => by simp [Matrix.mul_smul, Matrix.trace_smul])

/-- 9.70 {lit}`dim ℬ(V, W) = (dim V)(dim W)`: for bases {lit}`e` of {lit}`V` and
{lit}`f` of {lit}`W`, sending {lit}`β` to the matrix with entries {lit}`β(eⱼ, fₖ)` is an
isomorphism of {lit}`ℬ(V, W)` onto {lit}`Fᵐ'ⁿ` ({name}`LinearMap.toMatrix₂`). -/
@[avoiding Module.finrank_linearMap]
theorem finrank_bilinear [Finite F V] [Finite F W] :
    finrank F (V →ₗ[F] W →ₗ[F] F) = finrank F V * finrank F W := by
  rw [(LinearMap.toMatrix₂ (Module.finBasis F V) (Module.finBasis F W)).finrank_eq,
    Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]

/-! 9.71 Definition: tensor product, {lit}`V ⊗ W`, {lit}`v ⊗ w`.

Axler defines {lit}`V ⊗ W` to be {lit}`ℬ(V', W')`, with
{lit}`(v ⊗ w)(φ, τ) = φ(v)τ(w)`. We use mathlib's {name}`TensorProduct` (notation
{lit}`V ⊗[F] W`), a quotient of the free module on {lit}`V × W`, with
{lit}`v ⊗ₜ[F] w` for {lit}`v ⊗ w`. The isomorphism {lit}`tensorEquiv` below identifies it
with Axler's space. -/

example : Type _ := V ⊗[F] W

example (v : V) (w : W) : V ⊗[F] W := v ⊗ₜ[F] w

/-- The linear map {lit}`V ⊗ W → ℬ(V', W')` that takes {lit}`v ⊗ w` to the bilinear
functional {lit}`(φ, τ) ↦ φ(v)τ(w)`. -/
def toBilin (F V W : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] : V ⊗[F] W →ₗ[F] (Dual F V →ₗ[F] Dual F W →ₗ[F] F) :=
  TensorProduct.lift <| LinearMap.mk₂ F bilin_9_69_b
    (fun v₁ v₂ w => by ext φ τ; simp [bilin_9_69_b, add_mul])
    (fun c v w => by ext φ τ; simp [bilin_9_69_b, mul_assoc])
    (fun v w₁ w₂ => by ext φ τ; simp [bilin_9_69_b, mul_add])
    (fun c v w => by ext φ τ; simp [bilin_9_69_b, mul_left_comm])

@[simp] theorem toBilin_tmul (v : V) (w : W) (φ : Dual F V) (τ : Dual F W) :
    toBilin F V W (v ⊗ₜ[F] w) φ τ = φ v * τ w := by
  rw [toBilin, TensorProduct.lift.tmul]
  rfl

/-- {name}`toBilin` is injective: {lit}`∑ aⱼ,ₖ (eⱼ ⊗ fₖ)`, applied to the dual basis
functionals {lit}`(φ_M, τ_N)`, gives {lit}`a_{M,N}`. -/
theorem toBilin_injective [Finite F V] [Finite F W] :
    Function.Injective (toBilin F V W) := by
  let e := Module.finBasis F V
  let f := Module.finBasis F W
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (e.tensorProduct f).repr.map_eq_zero_iff.mp (Finsupp.ext fun p => ?_)
  have key : ∀ y : V ⊗[F] W,
      toBilin F V W y (e.coord p.1) (f.coord p.2) = (e.tensorProduct f).repr y p := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      rw [toBilin_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      rfl
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hy, hz]
  rw [← key, hx]
  rfl

/-- 9.71 mathlib's {lit}`V ⊗ W` is isomorphic to Axler's, which is {lit}`ℬ(V', W')`. -/
noncomputable def tensorEquiv (F V W : Type*) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Finite F V] [Finite F W] :
    V ⊗[F] W ≃ₗ[F] (Dual F V →ₗ[F] Dual F W →ₗ[F] F) :=
  LinearEquiv.ofInjectiveOfFinrankEq (toBilin F V W) toBilin_injective <| by
    rw [finrank_bilinear, LADR.Section_3F.finrank_dual_eq_finrank,
      LADR.Section_3F.finrank_dual_eq_finrank, Module.finrank_eq_card_basis
        ((Module.finBasis F V).tensorProduct (Module.finBasis F W)),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- 9.71 {lit}`(v ⊗ w)(φ, τ) = φ(v)τ(w)`. -/
theorem tensorEquiv_tmul [Finite F V] [Finite F W] (v : V) (w : W) (φ : Dual F V)
    (τ : Dual F W) : tensorEquiv F V W (v ⊗ₜ[F] w) φ τ = φ v * τ w :=
  toBilin_tmul v w φ τ

/-- 9.72 {lit}`dim(V ⊗ W) = (dim V)(dim W)`, by 9.70 for {lit}`V'` and {lit}`W'`, and
3.111. -/
@[avoiding Module.finrank_tensorProduct]
theorem finrank_tensorProduct [Finite F V] [Finite F W] :
    finrank F (V ⊗[F] W) = finrank F V * finrank F W := by
  rw [(tensorEquiv F V W).finrank_eq, finrank_bilinear,
    LADR.Section_3F.finrank_dual_eq_finrank, LADR.Section_3F.finrank_dual_eq_finrank]

/-! 9.73 Bilinearity of tensor product. -/

/-- 9.73 {lit}`(v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w`. -/
theorem add_tmul (v₁ v₂ : V) (w : W) :
    (v₁ + v₂) ⊗ₜ[F] w = v₁ ⊗ₜ[F] w + v₂ ⊗ₜ[F] w :=
  TensorProduct.add_tmul v₁ v₂ w

/-- 9.73 {lit}`v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂`. -/
theorem tmul_add (v : V) (w₁ w₂ : W) :
    v ⊗ₜ[F] (w₁ + w₂) = v ⊗ₜ[F] w₁ + v ⊗ₜ[F] w₂ :=
  TensorProduct.tmul_add v w₁ w₂

/-- 9.73 {lit}`λ(v ⊗ w) = (λv) ⊗ w = v ⊗ (λw)`. -/
theorem smul_tmul (l : F) (v : V) (w : W) :
    l • (v ⊗ₜ[F] w) = (l • v) ⊗ₜ[F] w ∧ (l • v) ⊗ₜ[F] w = v ⊗ₜ[F] (l • w) :=
  ⟨TensorProduct.smul_tmul' l v w, TensorProduct.smul_tmul l v w⟩

/-! 9.74 Basis of {lit}`V ⊗ W`. The doubly indexed list {lit}`{eⱼ ⊗ fₖ}` is a function on
{lit}`Fin m × Fin n`. -/

/-- For a linearly independent list {lit}`e₁, …, eₘ` there are {lit}`φ₁, …, φₘ ∈ V'`
with {lit}`φⱼ(eₖ)` equal to {lit}`1` if {lit}`j = k` and {lit}`0` otherwise. -/
theorem exists_dual_family [Finite F V] {m : ℕ} {e : Fin m → V}
    (he : LinearIndependent F e) :
    ∃ φ : Fin m → Dual F V, ∀ j k, φ j (e k) = if j = k then 1 else 0 := by
  obtain ⟨n, w, hle, hw, hwe⟩ := LADR.Section_2B.exists_basis_extending e he
  refine ⟨fun j => hw.toModuleBasis.coord (Fin.castLE hle j), fun j k => ?_⟩
  rw [← hwe k, ← hw.toModuleBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr ((Fin.castLE_injective hle).eq_iff.trans eq_comm) rfl rfl

/-- 9.74 (a) If {lit}`e₁, …, eₘ` and {lit}`f₁, …, fₙ` are linearly independent, then so
is {lit}`{eⱼ ⊗ fₖ}`: apply both sides of {lit}`∑ aⱼ,ₖ (eⱼ ⊗ fₖ) = 0` to
{lit}`(φ_M, τ_N)`. -/
@[avoiding LinearIndependent.tmul_of_flat_left]
theorem linearIndependent_tmul [Finite F V] [Finite F W] {m n : ℕ} {e : Fin m → V}
    {f : Fin n → W} (he : LinearIndependent F e) (hf : LinearIndependent F f) :
    LinearIndependent F (fun p : Fin m × Fin n => e p.1 ⊗ₜ[F] f p.2) := by
  obtain ⟨φ, hφ⟩ := exists_dual_family he
  obtain ⟨τ, hτ⟩ := exists_dual_family hf
  rw [Fintype.linearIndependent_iff]
  rintro a ha ⟨M, N⟩
  have h := congrArg (fun x => toBilin F V W x (φ M) (τ N)) ha
  simpa [hφ, hτ, Fintype.sum_prod_type] using h

/-- 9.74 (b) If {lit}`e₁, …, eₘ` is a basis of {lit}`V` and {lit}`f₁, …, fₙ` is a basis of
{lit}`W`, then {lit}`{eⱼ ⊗ fₖ}` is a basis of {lit}`V ⊗ W`: it is linearly independent by
(a) and has the right length by 9.72. -/
noncomputable def basis_tensorProduct {m n : ℕ} {e : Fin m → V} {f : Fin n → W}
    (he : IsBasis F e) (hf : IsBasis F f) :
    Module.Basis (Fin m × Fin n) F (V ⊗[F] W) :=
  have : Finite F V := Module.Finite.of_basis he.toModuleBasis
  have : Finite F W := Module.Finite.of_basis hf.toModuleBasis
  have hli := linearIndependent_tmul he.1 hf.1
  Module.Basis.mk hli <| (hli.span_eq_top_of_card_eq_finrank' <| by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_tensorProduct,
      ← LADR.Section_2C.isBasis_card_eq_finrank e he,
      ← LADR.Section_2C.isBasis_card_eq_finrank f hf]).ge

@[simp] theorem basis_tensorProduct_apply {m n : ℕ} {e : Fin m → V} {f : Fin n → W}
    (he : IsBasis F e) (hf : IsBasis F f) (p : Fin m × Fin n) :
    basis_tensorProduct he hf p = e p.1 ⊗ₜ[F] f p.2 := by
  rw [basis_tensorProduct, Module.Basis.mk_apply]

/-- The coefficient of {lit}`v ⊗ w` at {lit}`eⱼ ⊗ fₖ` is the product of the coefficient of
{lit}`v` at {lit}`eⱼ` and that of {lit}`w` at {lit}`fₖ`. -/
theorem basis_tensorProduct_repr_tmul {m n : ℕ} {e : Fin m → V} {f : Fin n → W}
    (he : IsBasis F e) (hf : IsBasis F f) (v : V) (w : W) (p : Fin m × Fin n) :
    (basis_tensorProduct he hf).repr (v ⊗ₜ[F] w) p =
      he.toModuleBasis.repr v p.1 * hf.toModuleBasis.repr w p.2 := by
  have h : basis_tensorProduct he hf = he.toModuleBasis.tensorProduct hf.toModuleBasis :=
    Module.Basis.eq_of_apply_eq fun q => by
      rw [basis_tensorProduct_apply, Module.Basis.tensorProduct_apply', he.toModuleBasis_apply,
        hf.toModuleBasis_apply]
  rw [h, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- 9.76 Example: the identification of {lit}`Fᵐ ⊗ Fⁿ` with the
{lit}`m`-by-{lit}`n` matrices, taking an element to its coefficients with respect to the
basis {lit}`{eⱼ ⊗ fₖ}` formed from the standard bases. -/
noncomputable def tensorToMatrix (F : Type*) [Field F] (m n : ℕ) :
    (Fin m → F) ⊗[F] (Fin n → F) ≃ₗ[F] Matrix (Fin m) (Fin n) F :=
  (basis_tensorProduct (LADR.Section_2B.isBasis_stdBasis m)
    (LADR.Section_2B.isBasis_stdBasis n)).equivFun ≪≫ₗ LinearEquiv.curry F F (Fin m) (Fin n)

/-- 9.76 {lit}`v ⊗ w` is identified with the matrix with {lit}`vⱼwₖ` in row {lit}`j`,
column {lit}`k`. -/
theorem tensorToMatrix_tmul {m n : ℕ} (v : Fin m → F) (w : Fin n → F) :
    tensorToMatrix F m n (v ⊗ₜ[F] w) = Matrix.vecMulVec v w := by
  ext j k
  have h : tensorToMatrix F m n (v ⊗ₜ[F] w) j k =
      (basis_tensorProduct (LADR.Section_2B.isBasis_stdBasis (F := F) m)
        (LADR.Section_2B.isBasis_stdBasis n)).repr (v ⊗ₜ[F] w) (j, k) := rfl
  rw [h, basis_tensorProduct_repr_tmul, LADR.Section_2B.isBasis_stdBasis_repr, LADR.Section_2B.isBasis_stdBasis_repr,
    Matrix.vecMulVec_apply]

/-! 9.77 Definition: bilinear map. A bilinear map from {lit}`V × W` to a vector space
{lit}`U` is linear in each slot; in mathlib this is {lit}`V →ₗ[F] W →ₗ[F] U`. -/

example : Type _ := V →ₗ[F] W →ₗ[F] U

/-! 9.78 Example: bilinear maps. A bilinear functional (9.68) is the special case
{lit}`U = F`. -/

/-- Second bullet: {lit}`Γ(v, w) = v ⊗ w` is a bilinear map from {lit}`V × W` to
{lit}`V ⊗ W`, mathlib's {name}`TensorProduct.mk`. -/
example : V →ₗ[F] W →ₗ[F] V ⊗[F] W := TensorProduct.mk F V W

example (v : V) (w : W) : TensorProduct.mk F V W v w = v ⊗ₜ[F] w := rfl

/-- Third bullet: {lit}`Γ(S, T) = ST` is a bilinear map from {lit}`ℒ(V) × ℒ(V)` to
{lit}`ℒ(V)`, mathlib's {name}`LinearMap.mul`. -/
example : (V →ₗ[F] V) →ₗ[F] (V →ₗ[F] V) →ₗ[F] (V →ₗ[F] V) := LinearMap.mul F (V →ₗ[F] V)

example (S T : V →ₗ[F] V) : LinearMap.mul F (V →ₗ[F] V) S T = S ∘ₗ T := rfl

/-- Fourth bullet: {lit}`Γ(v, T) = Tv` is a bilinear map from
{lit}`V × ℒ(V, W)` to {lit}`W`. -/
def bilin_9_78_d : V →ₗ[F] (V →ₗ[F] W) →ₗ[F] W :=
  LinearMap.mk₂ F (fun v T => T v)
    (fun v₁ v₂ T => by simp)
    (fun c v T => by simp)
    (fun v T₁ T₂ => by simp)
    (fun c v T => by simp)

/-! 9.79 Converting bilinear maps to linear maps. -/

/-- 9.79 (a) For a bilinear map {lit}`Γ : V × W → U` there is a unique linear map
{lit}`Γ̂ : V ⊗ W → U` with {lit}`Γ̂(v ⊗ w) = Γ(v, w)`: define {lit}`Γ̂` on the basis
{lit}`{eⱼ ⊗ fₖ}` by {lit}`Γ̂(eⱼ ⊗ fₖ) = Γ(eⱼ, fₖ)`, then expand {lit}`v` and {lit}`w`. In
mathlib {lit}`Γ̂` is {name}`TensorProduct.lift`. -/
@[avoiding TensorProduct.lift]
theorem existsUnique_linearMap_of_bilinear [Finite F V] [Finite F W]
    (Γ : V →ₗ[F] W →ₗ[F] U) :
    ∃! G : V ⊗[F] W →ₗ[F] U, ∀ v w, G (v ⊗ₜ[F] w) = Γ v w := by
  obtain ⟨m, e, he⟩ := LADR.Section_2B.exists_basis (F := F) (V := V)
  obtain ⟨n, f, hf⟩ := LADR.Section_2B.exists_basis (F := F) (V := W)
  let b := basis_tensorProduct he hf
  refine ⟨b.constr F fun p => Γ (e p.1) (f p.2), fun v w => ?_, fun G hG => b.ext fun p => ?_⟩
  · have hv := he.toModuleBasis.sum_repr v
    have hw := hf.toModuleBasis.sum_repr w
    simp only [IsBasis.toModuleBasis_apply] at hv hw
    conv_rhs => rw [← hv, ← hw]
    rw [Module.Basis.constr_apply_fintype, Fintype.sum_prod_type]
    simp only [Module.Basis.equivFun_apply, b, basis_tensorProduct_repr_tmul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  · rw [Module.Basis.constr_basis, basis_tensorProduct_apply, hG]

/-- 9.79 (b) For a linear map {lit}`T : V ⊗ W → U` there is a unique bilinear map
{lit}`T# : V × W → U` with {lit}`T#(v, w) = T(v ⊗ w)`. -/
theorem existsUnique_bilinear_of_linearMap (T : V ⊗[F] W →ₗ[F] U) :
    ∃! B : V →ₗ[F] W →ₗ[F] U, ∀ v w, B v w = T (v ⊗ₜ[F] w) :=
  ⟨(TensorProduct.mk F V W).compr₂ T, fun _ _ => rfl, fun _ hB => LinearMap.ext₂ hB⟩

/-! # Tensor Product of Inner Product Spaces -/

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- An inner product is determined by its values {lit}`⟨x, y⟩`. -/
theorem core_ext {H : Type*} [AddCommGroup H] [Module 𝕜 H] {c₁ c₂ : InnerProductSpace.Core 𝕜 H}
    (h : ∀ x y, c₁.inner x y = c₂.inner x y) : c₁ = c₂ := by
  obtain ⟨⟨⟨i₁⟩, _, _, _, _⟩, _⟩ := c₁
  obtain ⟨⟨⟨i₂⟩, _, _, _, _⟩, _⟩ := c₂
  obtain rfl : i₁ = i₂ := funext₂ h
  rfl

/-- 9.80 There is a unique inner product on {lit}`V ⊗ W` such that
{lit}`⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩⟨w, x⟩`. For orthonormal bases {lit}`e` and {lit}`f`, define
the inner product of {lit}`∑ bⱼ,ₖ eⱼ ⊗ fₖ` and {lit}`∑ cⱼ,ₖ eⱼ ⊗ fₖ` by 9.81. It is unique
because the elements {lit}`v ⊗ w` span {lit}`V ⊗ W`. An inner product is mathlib's
{name}`InnerProductSpace.Core`, which is conjugate linear in the first slot. -/
@[avoiding TensorProduct.inner_tmul]
theorem existsUnique_inner_tensorProduct [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 G] :
    ∃! core : InnerProductSpace.Core 𝕜 (E ⊗[𝕜] G),
      ∀ v u w x, core.inner (v ⊗ₜ[𝕜] w) (u ⊗ₜ[𝕜] x) = ⟪v, u⟫_𝕜 * ⟪w, x⟫_𝕜 := by
  let e := stdOrthonormalBasis 𝕜 E
  let f := stdOrthonormalBasis 𝕜 G
  have he : IsBasis 𝕜 e := ⟨e.orthonormal.linearIndependent, by
    rw [← OrthonormalBasis.coe_toBasis]; exact e.toBasis.span_eq⟩
  have hf : IsBasis 𝕜 f := ⟨f.orthonormal.linearIndependent, by
    rw [← OrthonormalBasis.coe_toBasis]; exact f.toBasis.span_eq⟩
  have he' : ∀ v j, he.toModuleBasis.repr v j = ⟪e j, v⟫_𝕜 := fun v j => by
    rw [show he.toModuleBasis = e.toBasis from Module.Basis.eq_of_apply_eq fun k => by
      rw [he.toModuleBasis_apply, OrthonormalBasis.coe_toBasis],
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hf' : ∀ w k, hf.toModuleBasis.repr w k = ⟪f k, w⟫_𝕜 := fun w k => by
    rw [show hf.toModuleBasis = f.toBasis from Module.Basis.eq_of_apply_eq fun k => by
      rw [hf.toModuleBasis_apply, OrthonormalBasis.coe_toBasis],
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  let b := basis_tensorProduct he hf
  have hexists : ∀ v u w x, ∑ p, conj (b.repr (v ⊗ₜ[𝕜] w) p) * b.repr (u ⊗ₜ[𝕜] x) p =
      ⟪v, u⟫_𝕜 * ⟪w, x⟫_𝕜 := fun v u w x => by
    rw [← e.sum_inner_mul_inner v u, ← f.sum_inner_mul_inner w x, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [b, basis_tensorProduct_repr_tmul, he', hf', map_mul, inner_conj_symm]
    ring
  have hself : ∀ x : E ⊗[𝕜] G, ∑ p, conj (b.repr x p) * b.repr x p =
      ((∑ p, ‖b.repr x p‖ ^ 2 : ℝ) : 𝕜) := fun x => by
    push_cast
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul _
  refine ⟨{ inner := fun x y => ∑ p, conj (b.repr x p) * b.repr y p
            conj_inner_symm := fun x y => ?_
            re_inner_nonneg := fun x => ?_
            add_left := fun x y z => ?_
            smul_left := fun x y r => ?_
            definite := fun x hx => ?_ }, hexists, fun core hcore => ?_⟩
  · simp only [map_sum, map_mul, RCLike.conj_conj, mul_comm]
  · rw [hself, RCLike.ofReal_re]
    positivity
  · simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  · rw [hself, RCLike.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity] at hx
    exact b.repr.map_eq_zero_iff.mp (Finsupp.ext fun p =>
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hx p (Finset.mem_univ p))))

  · refine core_ext fun x y => ?_
    show core.inner x y = ∑ p, conj (b.repr x p) * b.repr y p
    -- both sides are additive in each slot and agree on elements {lit}`v ⊗ w`
    have hadd : ∀ x y z, core.inner x (y + z) = core.inner x y + core.inner x z := fun x y z => by
      rw [← core.conj_inner_symm, core.add_left, map_add, core.conj_inner_symm,
        core.conj_inner_symm]
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      rw [core.add_left, h₁, h₂]
      simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    | tmul v w =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ =>
        rw [hadd, h₁, h₂]
        simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
      | tmul u x => rw [hcore, hexists]

/-- 9.82 Definition: the inner product on {lit}`V ⊗ W` is the one in 9.80. In mathlib
{lit}`V ⊗ W` is an inner product space by {name}`TensorProduct.instInnerProductSpace`,
which satisfies the defining equation. -/
theorem inner_tmul (v u : E) (w x : G) :
    ⟪v ⊗ₜ[𝕜] w, u ⊗ₜ[𝕜] x⟫_𝕜 = ⟪v, u⟫_𝕜 * ⟪w, x⟫_𝕜 :=
  TensorProduct.inner_tmul 𝕜 v u w x

/-- {lit}`‖v ⊗ w‖ = ‖v‖ ‖w‖`: take {lit}`u = v` and {lit}`x = w` in 9.82, then take square
roots. -/
@[avoiding TensorProduct.norm_tmul]
theorem norm_tmul (v : E) (w : G) : ‖v ⊗ₜ[𝕜] w‖ = ‖v‖ * ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h := inner_tmul (𝕜 := 𝕜) v v w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  rw [mul_pow]
  exact_mod_cast h

/-- 9.83 If {lit}`e₁, …, eₘ` and {lit}`f₁, …, fₙ` are orthonormal bases of {lit}`V` and
{lit}`W`, then {lit}`{eⱼ ⊗ fₖ}` is an orthonormal basis of {lit}`V ⊗ W`. It is a basis by
9.74(b), and {lit}`⟨eⱼ ⊗ fₖ, e_M ⊗ f_N⟩ = ⟨eⱼ, e_M⟩⟨fₖ, f_N⟩`. -/
@[avoiding OrthonormalBasis.tensorProduct]
theorem exists_orthonormalBasis_tmul {m n : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 E)
    (f : OrthonormalBasis (Fin n) 𝕜 G) :
    ∃ b : OrthonormalBasis (Fin m × Fin n) 𝕜 (E ⊗[𝕜] G),
      ∀ j k, b (j, k) = e j ⊗ₜ[𝕜] f k := by
  have he : IsBasis 𝕜 e := ⟨e.orthonormal.linearIndependent, by
    rw [← OrthonormalBasis.coe_toBasis]; exact e.toBasis.span_eq⟩
  have hf : IsBasis 𝕜 f := ⟨f.orthonormal.linearIndependent, by
    rw [← OrthonormalBasis.coe_toBasis]; exact f.toBasis.span_eq⟩
  refine ⟨(basis_tensorProduct he hf).toOrthonormalBasis ?_, fun j k => ?_⟩
  · rw [orthonormal_iff_ite]
    rintro ⟨j, k⟩ ⟨M, N⟩
    rw [basis_tensorProduct_apply, basis_tensorProduct_apply, inner_tmul,
      orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp f.orthonormal]
    simp only [Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  · rw [Module.Basis.coe_toOrthonormalBasis, basis_tensorProduct_apply]

end InnerProduct

/-! # Tensor Product of Multiple Vector Spaces

Axler gives no proofs in this subsection; we use mathlib's {name}`PiTensorProduct`. -/

section Multiple

/-! 9.84 Notation: {lit}`V₁, …, Vₘ`. The finite-dimensional vector spaces are a family
{lit}`Vi : Fin m → Type*`. The results hold for every {lit}`m`, not only {lit}`m > 1`. -/

variable {m : ℕ} {Vi : Fin m → Type*} [∀ i, AddCommGroup (Vi i)] [∀ i, Module F (Vi i)]

/-! 9.85 Definition: {lit}`m`-linear functional, the vector space
{lit}`ℬ(V₁, …, Vₘ)`. An {lit}`m`-linear functional on {lit}`V₁ × ⋯ × Vₘ` is linear in each
slot when the others are held fixed: a {name}`MultilinearMap` into {lit}`F`. -/

example (Vi : Fin m → Type*) [∀ i, AddCommGroup (Vi i)] [∀ i, Module F (Vi i)] : Type _ :=
  MultilinearMap F Vi F

example : Module F (MultilinearMap F Vi F) := inferInstance

/-- 9.86 Example: for {lit}`φₖ ∈ Vₖ'`, the product
{lit}`β(v₁, …, vₘ) = φ₁(v₁) ⋯ φₘ(vₘ)` is an {lit}`m`-linear functional. -/
def mlinear_9_86 (φ : ∀ i, Dual F (Vi i)) : MultilinearMap F Vi F :=
  (MultilinearMap.mkPiAlgebra F (Fin m) F).compLinearMap φ

theorem mlinear_9_86_apply (φ : ∀ i, Dual F (Vi i)) (v : ∀ i, Vi i) :
    mlinear_9_86 φ v = ∏ i, φ i (v i) := by
  rw [mlinear_9_86, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

/-- 9.87 {lit}`dim ℬ(V₁, …, Vₘ) = (dim V₁) ⋯ (dim Vₘ)`. -/
theorem finrank_multilinearForms [∀ i, Finite F (Vi i)] :
    finrank F (MultilinearMap F Vi F) = ∏ i, finrank F (Vi i) := by
  classical
  have hb := Basis.piTensorProduct (fun i => Module.finBasis F (Vi i))
  have : Module.Finite F (⨂[F] i, Vi i) := Module.Finite.of_basis hb
  rw [LinearEquiv.finrank_eq PiTensorProduct.lift, LADR.Section_3D.finrank_linearMap,
    Module.finrank_self, mul_one, Module.finrank_eq_card_basis hb, Fintype.card_pi]
  simp [Fintype.card_fin]

/-! 9.88 Definition: tensor product {lit}`V₁ ⊗ ⋯ ⊗ Vₘ`, {lit}`v₁ ⊗ ⋯ ⊗ vₘ`. Axler
defines it as {lit}`ℬ(V₁', …, Vₘ')`. mathlib's is {name}`PiTensorProduct`, written
{lit}`⨂[F] i, Vi i`, with elements {lit}`⨂ₜ[F] i, v i`; {lit}`piTensorEquiv` below
identifies the two. -/

example (Vi : Fin m → Type*) [∀ i, AddCommGroup (Vi i)] [∀ i, Module F (Vi i)] : Type _ :=
  ⨂[F] i, Vi i

example (v : ∀ i, Vi i) : ⨂[F] i, Vi i := ⨂ₜ[F] i, v i

/-- 9.89 {lit}`dim(V₁ ⊗ ⋯ ⊗ Vₘ) = (dim V₁) ⋯ (dim Vₘ)`. -/
theorem finrank_piTensorProduct [∀ i, Finite F (Vi i)] :
    finrank F (⨂[F] i, Vi i) = ∏ i, finrank F (Vi i) := by
  classical
  rw [Module.finrank_eq_card_basis
      (Basis.piTensorProduct (fun i => Module.finBasis F (Vi i))), Fintype.card_pi]
  simp [Fintype.card_fin]

/-- 9.88 mathlib's {lit}`V₁ ⊗ ⋯ ⊗ Vₘ` is isomorphic to Axler's, which is
{lit}`ℬ(V₁', …, Vₘ')`. -/
noncomputable def piTensorEquiv (F : Type*) [Field F] {m : ℕ} (Vi : Fin m → Type*)
    [∀ i, AddCommGroup (Vi i)] [∀ i, Module F (Vi i)] [∀ i, Finite F (Vi i)] :
    (⨂[F] i, Vi i) ≃ₗ[F] MultilinearMap F (fun i => Dual F (Vi i)) F :=
  have : Finite F (⨂[F] i, Vi i) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.finBasis F (Vi i))
  have : Finite F (⨂[F] i, Dual F (Vi i)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.finBasis F (Dual F (Vi i)))
  have : Finite F (MultilinearMap F (fun i => Dual F (Vi i)) F) :=
    Module.Finite.equiv PiTensorProduct.lift.symm
  LinearEquiv.ofInjectiveOfFinrankEq
    (PiTensorProduct.lift.symm.toLinearMap ∘ₗ PiTensorProduct.dualDistrib.flip)
    (by
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine (Module.forall_dual_apply_eq_zero_iff F x).mp fun g => ?_
      obtain ⟨y, rfl⟩ := PiTensorProduct.dualDistribEquiv.surjective g
      have hx' : PiTensorProduct.dualDistrib.flip x = 0 :=
        PiTensorProduct.lift.symm.map_eq_zero_iff.mp hx
      exact LinearMap.congr_fun hx' y)
    (by
      rw [finrank_piTensorProduct, finrank_multilinearForms]
      exact Finset.prod_congr rfl fun i _ => LADR.Section_3F.finrank_dual_eq_finrank.symm)

/-- 9.88 {lit}`(v₁ ⊗ ⋯ ⊗ vₘ)(φ₁, …, φₘ) = φ₁(v₁) ⋯ φₘ(vₘ)`. -/
theorem piTensorEquiv_tprod [∀ i, Finite F (Vi i)] (v : ∀ i, Vi i)
    (φ : ∀ i, Dual F (Vi i)) :
    piTensorEquiv F Vi (⨂ₜ[F] i, v i) φ = ∏ i, φ i (v i) :=
  PiTensorProduct.dualDistrib_apply φ v

/-- 9.90 If {lit}`b i` is a basis of {lit}`Vᵢ` for each {lit}`i`, then the tensor products
{lit}`b₁(p₁) ⊗ ⋯ ⊗ bₘ(pₘ)`, one for each choice of indices {lit}`p`, are a basis of
{lit}`V₁ ⊗ ⋯ ⊗ Vₘ`. -/
noncomputable def basis_piTensorProduct {κ : Fin m → Type*}
    (b : ∀ i, Module.Basis (κ i) F (Vi i)) :
    Module.Basis (∀ i, κ i) F (⨂[F] i, Vi i) :=
  Basis.piTensorProduct b

theorem basis_piTensorProduct_apply {κ : Fin m → Type*}
    (b : ∀ i, Module.Basis (κ i) F (Vi i)) (p : ∀ i, κ i) :
    basis_piTensorProduct b p = ⨂ₜ[F] i, b i (p i) :=
  Basis.piTensorProduct_apply b p

/-! 9.91 Definition: {lit}`m`-linear map. An {lit}`m`-linear map from
{lit}`V₁ × ⋯ × Vₘ` to a vector space {lit}`U` is a {name}`MultilinearMap` into
{lit}`U`. -/

example : Type _ := MultilinearMap F Vi U

/-! 9.92 Converting {lit}`m`-linear maps to linear maps. -/

/-- 9.92 (a) For an {lit}`m`-linear map {lit}`Γ` there is a unique linear map
{lit}`Γ̂ : V₁ ⊗ ⋯ ⊗ Vₘ → U` with {lit}`Γ̂(v₁ ⊗ ⋯ ⊗ vₘ) = Γ(v₁, …, vₘ)`, mathlib's
{name}`PiTensorProduct.lift`. -/
theorem existsUnique_linearMap_of_multilinear (Γ : MultilinearMap F Vi U) :
    ∃! G : (⨂[F] i, Vi i) →ₗ[F] U, ∀ v : ∀ i, Vi i, G (⨂ₜ[F] i, v i) = Γ v :=
  ⟨PiTensorProduct.lift Γ, fun v => PiTensorProduct.lift.tprod v,
    fun _ hG => PiTensorProduct.lift.unique hG⟩

/-- 9.92 (b) For a linear map {lit}`T : V₁ ⊗ ⋯ ⊗ Vₘ → U` there is a unique
{lit}`m`-linear map {lit}`T#` with {lit}`T#(v₁, …, vₘ) = T(v₁ ⊗ ⋯ ⊗ vₘ)`. -/
theorem existsUnique_multilinear_of_linearMap (T : (⨂[F] i, Vi i) →ₗ[F] U) :
    ∃! B : MultilinearMap F Vi U, ∀ v : ∀ i, Vi i, B v = T (⨂ₜ[F] i, v i) :=
  ⟨T.compMultilinearMap (PiTensorProduct.tprod F), fun _ => rfl,
    fun _ hB => MultilinearMap.ext hB⟩

end Multiple

/-! # Exercises 9D -/

/-- 9D.1 {lit}`v ⊗ w = 0` if and only if {lit}`v = 0` or {lit}`w = 0`. -/
@[avoiding TensorProduct.tmul_eq_zero_of_field]
theorem exercise_9D_1 (v : V) (w : W) :
    v ⊗ₜ[F] w = 0 ↔ v = 0 ∨ w = 0 := by
  sorry

/-- 9D.2: the vectors {lit}`v₁, v₂, v₃` in {lit}`ℝ³` to be found. -/
def v_9D_2 : Fin 3 → (Fin 3 → ℝ) := sorry

/-- 9D.2: the vectors {lit}`w₁, w₂, w₃` in {lit}`ℝ³` to be found. -/
def w_9D_2 : Fin 3 → (Fin 3 → ℝ) := sorry

/-- 9D.2 The six vectors are distinct and
{lit}`v₁ ⊗ w₁ + v₂ ⊗ w₂ + v₃ ⊗ w₃ = 0`, but none of {lit}`v₁ ⊗ w₁`, {lit}`v₂ ⊗ w₂`,
{lit}`v₃ ⊗ w₃` is a scalar multiple of another. -/
theorem exercise_9D_2 :
    Function.Injective (Sum.elim v_9D_2 w_9D_2) ∧
      ∑ i, v_9D_2 i ⊗ₜ[ℝ] w_9D_2 i = 0 ∧
      ∀ i j, i ≠ j → ∀ c : ℝ, v_9D_2 i ⊗ₜ[ℝ] w_9D_2 i ≠ c • (v_9D_2 j ⊗ₜ[ℝ] w_9D_2 j) := by
  sorry

/-- 9D.3 If {lit}`v₁, …, vₘ` is linearly independent and
{lit}`v₁ ⊗ w₁ + ⋯ + vₘ ⊗ wₘ = 0`, then {lit}`w₁ = ⋯ = wₘ = 0`. -/
theorem exercise_9D_3 {m : ℕ} (v : Fin m → V) (w : Fin m → W)
    (hv : LinearIndependent F v) (h : ∑ i, v i ⊗ₜ[F] w i = 0) :
    ∀ i, w i = 0 := by
  sorry

/-- 9D.4 If {lit}`dim V > 1` and {lit}`dim W > 1`, then
{lit}`{v ⊗ w : (v, w) ∈ V × W}` is not a subspace of {lit}`V ⊗ W`. -/
theorem exercise_9D_4 [Finite F V] [Finite F W]
    (hV : 1 < finrank F V) (hW : 1 < finrank F W) :
    ¬ ∃ X : Submodule F (V ⊗[F] W),
      (X : Set (V ⊗[F] W)) = Set.range fun p : V × W => p.1 ⊗ₜ[F] p.2 := by
  sorry

/-- 9D.5 With {lit}`v ⊗ w` identified with a matrix as in 9.76, the set
{lit}`{v ⊗ w : v ∈ Fᵐ, w ∈ Fⁿ}` is the set of {lit}`m`-by-{lit}`n` matrices of rank at
most one. -/
theorem exercise_9D_5 (m n : ℕ) :
    Set.range (fun p : (Fin m → F) × (Fin n → F) => tensorToMatrix F m n (p.1 ⊗ₜ[F] p.2)) =
      {A | A.rank ≤ 1} := by
  sorry

/-- 9D.6 The analogous description of the {lit}`m`-by-{lit}`n` matrices of rank at most
two: they are the sums {lit}`v₁ ⊗ w₁ + v₂ ⊗ w₂`. -/
theorem exercise_9D_6 (m n : ℕ) :
    {A | ∃ v₁ v₂ : Fin m → F, ∃ w₁ w₂ : Fin n → F,
        A = tensorToMatrix F m n (v₁ ⊗ₜ[F] w₁ + v₂ ⊗ₜ[F] w₂)} =
      {A | A.rank ≤ 2} := by
  sorry

/-- 9D.7 If {lit}`dim V > 2` and {lit}`dim W > 2`, then
{lit}`{v₁ ⊗ w₁ + v₂ ⊗ w₂} ≠ V ⊗ W`. -/
theorem exercise_9D_7 [Finite F V] [Finite F W]
    (hV : 2 < finrank F V) (hW : 2 < finrank F W) :
    {x : V ⊗[F] W | ∃ v₁ v₂ : V, ∃ w₁ w₂ : W, x = v₁ ⊗ₜ[F] w₁ + v₂ ⊗ₜ[F] w₂} ≠ Set.univ := by
  sorry

/-- 9D.8 If {lit}`v₁ ⊗ w₁ + ⋯ + vₘ ⊗ wₘ = 0` and {lit}`Γ : V × W → U` is bilinear,
then {lit}`Γ(v₁, w₁) + ⋯ + Γ(vₘ, wₘ) = 0`. -/
theorem exercise_9D_8 {m : ℕ} (v : Fin m → V) (w : Fin m → W)
    (h : ∑ i, v i ⊗ₜ[F] w i = 0) (Γ : V →ₗ[F] W →ₗ[F] U) :
    ∑ i, Γ (v i) (w i) = 0 := by
  sorry

/-- 9D.9 For {lit}`S ∈ ℒ(V)` and {lit}`T ∈ ℒ(W)` there is a unique operator on
{lit}`V ⊗ W` taking {lit}`v ⊗ w` to {lit}`Sv ⊗ Tw`. It is called {lit}`S ⊗ T`, and is
{name}`TensorProduct.map` in the exercises below. -/
@[avoiding TensorProduct.map]
theorem exercise_9D_9 (S : V →ₗ[F] V) (T : W →ₗ[F] W) :
    ∃! P : V ⊗[F] W →ₗ[F] V ⊗[F] W,
      ∀ v w, P (v ⊗ₜ[F] w) = (S v) ⊗ₜ[F] (T w) := by
  sorry

/-- 9D.10 {lit}`S ⊗ T` is invertible iff both {lit}`S` and {lit}`T` are.
({lit}`V, W ≠ {0}`: if {lit}`V = {0}` then {lit}`S ⊗ T` is invertible for every
{lit}`T`.) -/
theorem exercise_9D_10a [Finite F V] [Finite F W] [Nontrivial V] [Nontrivial W]
    (S : V →ₗ[F] V) (T : W →ₗ[F] W) :
    IsInvertible (TensorProduct.map S T) ↔ IsInvertible S ∧ IsInvertible T := by
  sorry

/-- 9D.10 If {lit}`S` and {lit}`T` are invertible then
{lit}`(S ⊗ T)⁻¹ = S⁻¹ ⊗ T⁻¹`. -/
theorem exercise_9D_10b {S : V →ₗ[F] V} {T : W →ₗ[F] W} (hS : IsInvertible S)
    (hT : IsInvertible T) (hST : IsInvertible (TensorProduct.map S T)) :
    hST.inv = TensorProduct.map hS.inv hT.inv := by
  sorry

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜]

/-- 9D.11 {lit}`(S ⊗ T)* = S* ⊗ T*`. -/
theorem exercise_9D_11 {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (S : E →ₗ[𝕜] E) (T : G →ₗ[𝕜] G) :
    (TensorProduct.map S T)∗ = TensorProduct.map S∗ T∗ := by
  sorry

variable {m : ℕ} {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace 𝕜 (E i)]

/-- 9D.12 There is a unique inner product on {lit}`V₁ ⊗ ⋯ ⊗ Vₘ` such that
{lit}`⟨v₁ ⊗ ⋯ ⊗ vₘ, u₁ ⊗ ⋯ ⊗ uₘ⟩ = ⟨v₁, u₁⟩ ⋯ ⟨vₘ, uₘ⟩`. -/
theorem exercise_9D_12 [∀ i, FiniteDimensional 𝕜 (E i)] :
    ∃! core : InnerProductSpace.Core 𝕜 (⨂[𝕜] i, E i),
      ∀ v u : ∀ i, E i,
        core.inner (⨂ₜ[𝕜] i, v i) (⨂ₜ[𝕜] i, u i) = ∏ i, ⟪v i, u i⟫_𝕜 := by
  sorry

/-- 9D.13 With the inner product of 9D.12, the tensor products
{lit}`e¹_{p₁} ⊗ ⋯ ⊗ eᵐ_{pₘ}` of elements of orthonormal bases of {lit}`V₁, …, Vₘ` are an
orthonormal basis of {lit}`V₁ ⊗ ⋯ ⊗ Vₘ`. -/
theorem exercise_9D_13 {n : Fin m → ℕ} (e : ∀ i, OrthonormalBasis (Fin (n i)) 𝕜 (E i))
    (core : InnerProductSpace.Core 𝕜 (⨂[𝕜] i, E i))
    (hcore : ∀ v u : ∀ i, E i,
      core.inner (⨂ₜ[𝕜] i, v i) (⨂ₜ[𝕜] i, u i) = ∏ i, ⟪v i, u i⟫_𝕜) :
    ∃ b : Module.Basis (∀ i, Fin (n i)) 𝕜 (⨂[𝕜] i, E i),
      (∀ p, b p = ⨂ₜ[𝕜] i, e i (p i)) ∧
        ∀ p q, core.inner (b p) (b q) = if p = q then 1 else 0 := by
  sorry

end InnerProduct

end LADR.Section_9D
