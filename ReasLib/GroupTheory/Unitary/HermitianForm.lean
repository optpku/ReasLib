/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.LinearAlgebra.Matrix.IntegralGroup
import ReasLib.LinearAlgebra.Matrix.Congruence
import ReasLib.MeasureTheory.Constructions.Matrix
import ReasLib.MeasureTheory.Group.Units

/-! # Unitary groups of Hermitian forms over star rings -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

variable {m n R S : Type*}

/-- The complex diagonal matrix whose diagonal entries are the signs s_i = ±1. -/
def signMatrix (s : n → ℤˣ) := diagonal (s · : n → ℂ)

@[simp] lemma signMatrix_one : @signMatrix n 1 = 1 := by simp [signMatrix]

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

lemma signMatrix_mul_self : signMatrix ε * signMatrix ε = 1 := by simp [signMatrix, ← Int.cast_mul]

variable [StarRing R] [StarRing S] (J : Matrix n n R) (f : R →+* S)

/-- The unitary group U(J) of a matrix J over a commutative ring with involution: the g in
GL_n(R) with gᴴJg = J. -/
def U : Subgroup (GL n R) :=
  ⟨⟨⟨{g | _ᴴ * J * g.1 = J}, gram_mul_of_gram_eq⟩, by simp⟩, gram_inv_of_gram_eq⟩

/-- For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε). -/
abbrev USign := U (signMatrix ε)

variable {J} (g : U J) (hf : ∀ x, f (star x) = star (f x) := by simp)

lemma mem_U {g} : g ∈ U J ↔ g.1ᴴ * J * g = J := .rfl

instance : CoeOut (U J) (Matrix n n R) := ⟨(·.1)⟩

namespace U

lemma form_mul_inv_eq : J * g⁻¹ = g.1.1ᴴ * J := (mul_inv_eq_iff_eq_mul _).2 g.2.symm

lemma coe_inv (hJ : J * J = 1) (g : U J) : g⁻¹ = J * g.1.1ᴴ * J := by grind [form_mul_inv_eq]

/-- For g in the unitary group of the identity matrix over a commutative ring R with involution,
the matrix of g⁻¹ is the conjugate transpose gᴴ. -/
lemma inv_val_eq_conjTranspose (g : U (1 : Matrix n n R)) : g⁻¹.1.1 =
  gᴴ := by grind [form_mul_inv_eq]

lemma gram_invariant {a b} (A : Matrix n a R) (B : Matrix n b R) : (g.1.1 * A)ᴴ * J * (g.1.1 * B) =
  Aᴴ * J * B := by simp [Matrix.mul_assoc, ← form_mul_inv_eq]

lemma form_mulVec_mulVec x y : star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by
  simp [star_mulVec, ↓dotProduct_mulVec, mem_U.1]

/-- For invertible J and a matrix M with MᴴJM = J, the element of U(J) with matrix M. -/
@[simps! coe_val] def of (hJ : IsUnit J) M (h : Mᴴ * J * M = J) : U J :=
  ⟨(isUnit_of_mul_isUnit_right (h ▸ hJ)).unit, h⟩

/-- For a ring homomorphism f commuting with the involutions and carrying J to J', the
homomorphism U(J) → U(J') applying f to each entry. -/
def map {J J'} (h : Matrix.map J f = J' := by simp) : U (n := n) J →* U J' := .codRestrict
  ((GeneralLinearGroup.map f).comp (U J).subtype) _ fun g ↦
  h ▸ by erw [mem_U, ← map_conjTranspose_mul_mul f hf, g.2]

variable {f}

lemma mem_range_map (inj : Injective f) (hJ : IsUnit J) {J'} (h : J.map f = J') {g M}
  (e : M.map f = ↑g) : ∃ k, k.1.1 = M ∧ map f hf h k = g := ⟨of hJ _
  (map_injective inj (by grind [map_conjTranspose_mul_mul, mem_U])), rfl, Subtype.ext (ext e)⟩

/-- For x in GL_n(R) with xᴴJx = J', the isomorphism U(J') ≅ U(J), g ↦ x g x⁻¹. -/
@[simps! apply_coe symm_apply_coe] def conj (x : GL n R) {J J'} (h : x.1ᴴ * J * x = J') :
  U J' ≃* U J := by use! fun g ↦ ⟨_, gram_mul_of_gram_eq (gram_mul_of_gram_eq h g.2)
  (gram_inv_of_gram_eq h)⟩, fun g ↦ ⟨_, gram_mul_of_gram_eq
  (gram_mul_of_gram_eq (gram_inv_of_gram_eq h) g.2) h⟩ <;> intro <;> simp [mul_assoc]

/-- For J with unit determinant, the determinant as a homomorphism from U(J) to the group of
elements u of R with uū = 1. -/
def det (hJ : IsUnit J.det) : U J →* unitary R := .mk' (fun g ↦ ⟨_, by
  simpa [unitary, mul_comm, mul_assoc, hJ.mul_eq_left] using congr($(g.2).det)⟩) (by simp)

lemma continuous_map [TopologicalSpace R] [TopologicalSpace S] (hf : Continuous f := by fun_prop)
    {h J' h'} : Continuous (map f h h' : U J → U J') := .subtype_mk (by simp; fun_prop) _

end U

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] (J : Matrix n n R)

lemma isClosed_U [T2Space R] : IsClosed (SetLike.coe (U J)) := by apply isClosed_eq <;> fun_prop

instance [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (U J) :=
  (isClosed_U J).locallyCompactSpace

instance [PolishSpace R] : PolishSpace (U J) := (isClosed_U J).polishSpace

variable {J} [T2Space R]

omit [IsTopologicalRing R] [ContinuousStar R] in
lemma isClosed_of_entries_eq_one {S : Subgroup (U J)} {p : _ → _ → Prop} (h : ∀ {g}, g ∈ S ↔ ∀ i j,
  p i j → g.1.1 i j = (1 : Matrix ..) i j) : @IsClosed (U J) _ S := isClosed_of_closure_subset
  fun _ ↦ (h.2 fun _ _ e ↦ EqOn.closure (fun _ ↦ (h.1 · _ _ e)) (by fun_prop) (by fun_prop) ·)

/-- For invertible J over a Hausdorff topological commutative ring with continuous involution,
the map sending an element of U(J) to its matrix is a closed embedding. -/
lemma U.isClosedEmbedding_mat (hJ : IsUnit J) : IsClosedEmbedding (·.1.1 : U J → _) :=
  .of_comp (isEmbedding_graph (f := (op <| J⁻¹ * ·ᴴ * J)) (by fun_prop)) (by
    simpa [← isUnit_iff_isUnit_det, *, ↓comp_def, ← form_mul_inv_eq, mul_assoc] using
      isClosedEmbedding_embedProduct.comp (isClosed_U _).isClosedEmbedding_subtypeVal)

lemma U_one_mem_unitaryGroup (h : U 1) :
  h.1.1 ∈ unitaryGroup n ℂ := by simp [unitary, star, ← U.inv_val_eq_conjTranspose]

instance : CompactSpace (U (1 : Matrix n n ℂ)) := ⟨(eq_univ_of_forall (by simp [mem_matrix,
  entry_norm_bound_of_unitary, U_one_mem_unitaryGroup])).subst
  ((U.isClosedEmbedding_mat isUnit_one).isCompact_preimage (isCompact_closedBall 0 1).matrix)⟩

instance : CompactSpace (U (@signMatrix n 1)) := signMatrix_one.substr inferInstance

instance U.borelSpace {J : Matrix n n ℂ} : BorelSpace (U J) := inferInstance

scoped[Sgn] attribute [simp] Int.units_ne_iff_eq_neg

variable {M} [Monoid M] {R n : _} [CommRing R] [Fintype n] [StarRing R] {G} [Group G] {K : Subgroup
  G}

/-- The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying entrywise a
ring endomorphism σ commuting with the involution. -/
abbrev U.mapEnd {σ} hσ := (map σ hσ : Monoid.End (U (1 : Matrix n n R)))

variable {A : _} [CommRing A] (R : Subring A) {n : _} [Fintype n] {e : A} (he : IsIdempotentElem e)

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul

/-- For a self-adjoint idempotent e of A, the endomorphism g ↦ e·g + (1−e)·1 of the unitary group of
the identity form, the g in GL_n(A) with gᴴg = 1. -/
def U.cutAt [StarRing A] (hs : star e = e) := ((cutGL (n := n) he).comp (U 1).subtype).codRestrict
  (U 1) (by simp_all [mem_U, cutGL, he.eq])
