/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.LinearAlgebra.Matrix.ClassicalInstances
import ReasLib.Algebra.BigOperators.FiniteSum

/-! # Integral general linear groups and congruence subgroups -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section

attribute [-simp] Unitary.mul_star_self_of_mem

attribute [fun_prop] Continuous.mul_const

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

attribute [simp] Matrix.one_apply conjTranspose_fromCols_eq_fromRows_conjTranspose
  conjTranspose_fromRows_eq_fromCols_conjTranspose fromCols_mul_fromRows fromCols_mul_fromBlocks
  fromBlocks_mul_fromRows fromCols_map fromRows_map fromBlocks_multiply fromBlocks_conjTranspose
  fromBlocks_map

/-- Matrices entry by entry: equations, products, products with vectors. -/
lemma entrywise.{u} {R} {m : Type u} : (∀ {n : Type u} {A B : Matrix m n R}, A = B ↔
    ∀ i j, A i j = B i j) ∧ ∀ [Fintype m] [Semiring R], (∀ v w : m → R, v ⬝ᵥ w = ∑ i, v i * w i) ∧
    ∀ {l : Type u} (A : Matrix l m R) i, (∀ v, (A *ᵥ v) i = ∑ j, A i j * v j) ∧
    ∀ {n : Type u} (B : Matrix m n R) k, (A * B) i k = ∑ j, A i j * B j k := by bound

scoped[MatMul] attribute [simp] Matrix.mul_assoc Matrix.mul_add Matrix.add_mul Matrix.sub_mul
  Matrix.mul_sub

variable {m n R S : Type*}

/-- For a map u: m → n of index sets, the n×m matrix whose j-th column is the standard basis
vector e_{u(j)}. -/
def inclMatrix R [Zero R] [One R] (u : m → n) := (1 : Matrix n n R).submatrix id u

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

lemma mul_inclMatrix {l} (M : Matrix l n R) (u : m → n) : M * inclMatrix R u = M.submatrix id u :=
  mul_submatrix_one 1 ..

/-- The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R) with these
entries. -/
def diagGL : (n → Rˣ) →* GL n R :=
  (Units.map (diagonalRingHom n R).1).comp MulEquiv.piUnits.symm.toMonoidHom

@[simp] lemma coe_diagGL (t : n → Rˣ) : (diagGL t).1 = diagonal fun i ↦ ↑(t i) := rfl

/-- The transpose of g, as an element of GL_n(R). -/
@[simps] def transposeGL (g : GL n R) : GL n R := by use gᵀ, g⁻¹.1ᵀ <;> simp [← transpose_mul]

/-- For distinct indices i, j and a in R, the element 1 + aE_{ij} of GL_n(R), with inverse 1 −
aE_{ij}. -/
@[simps] def transvectionGL {i j : n} (h : i ≠ j) (a : R) : GL n R := by
  use transvection i j a, transvection i j (-a) <;> simp [transvection_mul_transvection_same, h]

/-- For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O whose
inverse has entries in O. -/
def intGL n [Fintype n] (O : Subring R) := (GeneralLinearGroup.map (n := n) O.subtype).range

lemma mem_intGL {g} : g ∈ intGL n O ↔ (∀ i j, g i j ∈ O) ∧ ∀ i j, g⁻¹ i j ∈ O := ⟨(·.choose_spec
  ▸ by simp [← map_inv]), fun ⟨a, b⟩ ↦ ⟨.mkOfMulEqOne (⟨_, a · ·⟩) (⟨_, b · ·⟩)
  (map_injective O.subtype_injective (Matrix.map_mul.trans (g.3.trans (by simp)))), rfl⟩⟩

/-- For a ring homomorphism f: O → S, the homomorphism GL_n(O) → GL_n(S) applying f to each
entry. -/
def intGL.map (f : O →+* S) : intGL n O →* GL n S := (GeneralLinearGroup.map f).comp (.toHomUnits
  (by use! fun k ↦ of (⟨_, (mem_intGL.1 k.2).1 · ·⟩) <;> aesop (add simp mul_apply)))

variable {f : O →+* S} {k : intGL n O}

@[simp] lemma intGL.map_apply i j : map f k i j = f ⟨_, (mem_intGL.1 k.2).1 i j⟩ := rfl

lemma intGL.map_eq_one : map f k = 1 ↔ ∀ i j, f (⟨_, (mem_intGL.1 k.2).1 i j⟩ - ⟨_, (mem_intGL.1
  (one_mem _)).1 i j⟩) = 0 := by simp [GeneralLinearGroup.ext_iff, ← (map f).map_one, -map_one]

@[simp] lemma mem_span_singleton_iff_exists_mul {a x} : x ∈ O ∙ a ↔ ∃ y ∈ O, x = a * y := by
  simp [Submodule.mem_span_singleton, O.smul_def, mul_comm, eq_comm]

/-- The group of matrices in GL_n(O) whose rows e(i) are congruent to those of 1 modulo M; for e
the identity, the principal congruence subgroup of level M. -/
def congruenceGL (M : Submodule O R) (e : m → n) := Subgroup.ofDiv
  {g ∈ intGL n O | ∀ i j, (g.1 - 1) (e i) j ∈ M} ⟨1, by simp⟩ fun g ⟨a, b⟩ k ⟨c, d⟩ ↦ ⟨div_mem a c,
  fun i j ↦ (congrFun₂ (by simp [sub_mul] : (k.2ᵀ * (_ - _)ᵀ)ᵀ = _) ..).subst
  (M.sum_smul_mem (⟨_, (mem_intGL.1 c).2 · j⟩) fun l _ ↦ sub_mem (b ..) (d ..))⟩

variable {A : _} [CommRing A] (R : Subring A) {n : _} [Fintype n] {e : A} (he : IsIdempotentElem e)

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul

/-- For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of GL_n(A). -/
def cutGL : GL n A →* GL n A := Units.map ⟨⟨(e • · + (1 - e) • 1), by simp⟩, by simp [he.eq]⟩
