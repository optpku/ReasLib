/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Matrix.DeterminantBounds
import ReasLib.LinearAlgebra.Matrix.ClassicalInstances

/-! # Principal minors, Jacobi’s formula and determinant bounds -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option pp.unicode.fun true

noncomputable section

open Matrix ComplexConjugate CStarAlgebra MatrixOrder Norms.L2Operator Function
open scoped ComplexOrder
variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]
  {x b : Matrix n n 𝕜} (y : Matrix n n 𝕜) {p} [@DecidablePred n p]

/-- The principal minor of the real or complex matrix y on the set of indices satisfying the condition p. -/
def principalMinor p [@DecidablePred n p] : 𝕜 := (toSquareBlockProp y p).det

/-- A principal minor of size k of x has modulus at most ‖x‖^k (operator norm). -/
lemma norm_principalMinor_le_pow {x : Matrix n n ℂ} : ‖principalMinor x p‖ ≤ ‖x‖ ^ Fintype.card {i // p i} := by
  simpa [← sq, pow_right_comm, sq_le_sq, toBlock_diagonal_self] using!
    Matrix.PosSemidef.norm_det_le_of_sub_posSemidef
    (x.toBlock p p).posSemidef_conjTranspose_mul_self (le_of_add_le_of_nonneg_left
    ((toBlock_mul_eq_add p p p _ x).ge.trans (star_mul_le_algebraMap_norm_sq (a := x).submatrix
    _)) (posSemidef_conjTranspose_mul_self _).nonneg) (B := toBlock _ p p)

attribute [local aesop 1%] congr

attribute [local simp] Matrix.one_apply Fintype.sum_eq_zero toSquareBlockProp

@[local simp low] lemma principalMinor_eq_det : principalMinor x p =
  (1 - diagonal (if p · then 1 else 0) * (1 - x)).det := by rw [twoBlockTriangular_det₀ _ p,
  principalMinor, (_ : toSquareBlockProp _ (¬p ·) = 1)] <;> aesop

lemma principalMinor_fromBlocks {y p} [@DecidablePred (n ⊕ m) p] :
  principalMinor (fromBlocks x 0 0 y) p = principalMinor x (p <| .inl
  ·) * principalMinor y (p <| .inr ·) := by simp [← det_fromBlocks_zero₂₁' _ _ 0, fromBlocks]; aesop

@[simp] lemma principalMinor_blockDiagonal (u : m → Matrix n n 𝕜) p [@DecidablePred (m × n) p] : principalMinor
  ((blockDiagonal u).submatrix .swap .swap) p = ∏ τ, principalMinor (u τ) (p ⟨τ, ·⟩) := by
  simp [← det_blockDiagonal, blockDiagonal, ← det_reindex_self (.prodComm m _)]; aesop

/-- Jacobi's complementary minor identity: for a real or complex square matrix x with det x ≠ 0, the
principal minor of x⁻¹ on the indices satisfying p equals the principal minor of x on the
complementary indices divided by det x. -/
lemma jacobi_complementary_minor (hx : x.det ≠ 0) : principalMinor x⁻¹ p =
  principalMinor x (¬p ·) / x.det := by simp [field, ← det_mul, mul_sub, sub_mul]; aesop

@[fun_prop] lemma continuous_principalMinor : Continuous (fun x : Matrix n n 𝕜 => principalMinor x p) := by simp; fun_prop

lemma principalMinor_of_forall (h : ∀ i, p i) : principalMinor x p = x.det := by aesop

lemma principalMinor_of_forall_not (h : ∀ i, ¬p i) : principalMinor x p = 1 := by aesop

@[simp] lemma principalMinor_one : principalMinor (1 : Matrix n n 𝕜) p = 1 := by simp

@[simp] lemma principalMinor_transpose : principalMinor xᵀ p = principalMinor x p := det_transpose _

@[simp] lemma principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p) :=
  det_conjTranspose _

/-- If x_ij = 0 or b_jk = 0 whenever i and k satisfy p and j does not, the principal minors on p
satisfy Δ_p(xb) = Δ_p(x)Δ_p(b). -/
lemma principalMinor_mul (h : ∀ i j k, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
  principalMinor (x * b) p = principalMinor x p * principalMinor b p := by
  simp [principalMinor, toBlock_mul_eq_add p p, ← det_mul]; congr; aesop (add simp mul_apply)

lemma principalMinor_submatrix (e : m ≃ n) : principalMinor (x.submatrix e e) (p <| e ·) =
  principalMinor x p := .symm (det_submatrix_equiv_self e.subtypeEquivOfSubtype _).symm

lemma norm_det_le_norm_pow {x : Matrix n n ℂ} : ‖x.det‖ ≤ ‖x‖ ^ Fintype.card
  n := by simpa using norm_principalMinor_le_pow (x := x) (p := ⊤)

/-- Fischer’s inequality on the union of disjoint index sets. -/
lemma norm_principalMinor_le_mul {z : Matrix n n 𝕜} (hz : z.PosSemidef) p q {r}
  [DecidablePred p] [DecidablePred q] [DecidablePred r] (h : ∀ i, p i → ¬q i) (e : ∀ i, r i ↔ p i ∨
  q i) : ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖ := by
  rw [principalMinor,
    ← det_reindex_self (.trans (.subtypeEquivRight e) (subtypeOrEquiv p q (by tauto)))]
  exact (hz.submatrix _).norm_det_le_mul_diag_blocks
