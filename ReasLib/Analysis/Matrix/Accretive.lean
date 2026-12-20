/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.ApplyFun

/-! # Accretive matrices and the Ostrowski–Taussky determinant inequality -/

@[expose] public noncomputable section

open scoped ComplexOrder
open Matrix Polynomial

namespace Matrix

variable {ι 𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- A matrix is strictly accretive if its Hermitian part is positive definite. -/
def IsAccretive (A : Matrix ι ι 𝕜) := (A + Aᴴ).PosDef

lemma PosDef.isAccretive (h : A.PosDef) : A.IsAccretive := h.add h.conjTranspose

/-- An accretive matrix has trivial kernel over both ℝ and ℂ. -/
lemma IsAccretive.det_ne_zero [Fintype ι] [DecidableEq ι] (h : A.IsAccretive) : A.det ≠ 0 := by
  classical
  intro hz
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have hp := h.dotProduct_mulVec_pos hx
  rw [add_mulVec, dotProduct_add, dotProduct_mulVec _ (Aᴴ) _, ← star_mulVec, he] at hp
  simp at hp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ostrowski–Taussky inequality: if H is a positive semidefinite complex n × n matrix and
Θ + Θ* − H is positive semidefinite, then |det H| ≤ 2^n |det Θ|. -/
lemma PosSemidef.ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ Fintype.card n * ‖Θ.det‖ := by
  classical
  by_cases hz : H.det = 0
  · simp [hz]
  have k := (H⁻¹ * (2 : ℂ) • Θ).charpoly.roots.prod_induction (1 ≤ ‖·‖)
  simp [← det_eq_prod_roots_charpoly, field, eval_charpoly, ← exists_mulVec_eq_zero_iff] at k
  refine k (by bound) fun l _ v o e ↦ ?_
  simp [sub_mulVec, smul_mulVec, sub_eq_zero] at e
  apply_fun (star v ⬝ᵥ H *ᵥ · |>.re) at e
  cases h.dotProduct_mulVec_nonneg v
  have hadj (x y : n → ℂ) : star (Θ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Θᴴ *ᵥ y := by
    rw [star_mulVec, dotProduct_mulVec]
  simp only [mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hz)] at e
  simp_all [sub_mulVec, add_mulVec, ← hadj, star_dotProduct (Θ *ᵥ v)]
  nlinarith! [l.re_le_norm, (hH.posDef_iff_det_ne_zero.2 ‹_›).re_dotProduct_pos o]

end Matrix

end
