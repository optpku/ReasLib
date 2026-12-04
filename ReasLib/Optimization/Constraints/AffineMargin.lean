module

public import ReasLib.Optimization.Farkas
import ReasLib.LinearAlgebra.Matrix.Dual

public section

open scoped BigOperators Matrix

/-- An infeasible finite family of real affine inequalities admits nonnegative weights
whose weighted affine sum is bounded below by a strictly positive constant everywhere. -/
theorem AffineMap.exists_positiveMargin_of_infeasible {n m : ℕ}
    (a : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ)
    (hinfeasible : ¬ ∃ x, ∀ j, a j x ≤ 0) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ ∑ j, w j * a j x := by
  let A : Matrix (Fin m) (Fin n) ℝ := fun j i => (a j).linear (Pi.single i 1)
  let b : Fin m → ℝ := fun j => -a j 0
  have hdecomp (x : Fin n → ℝ) (j : Fin m) : a j x = (A *ᵥ x) j - b j := by
    have ha := congrFun (AffineMap.decomp (f := a j)) x
    have hlin : (a j).linear x = (A *ᵥ x) j := by
      simpa [A, Matrix.mulVec, dotProduct_comm] using
        linearMap_eq_dotProduct_piSingle (a j).linear x
    simpa [hlin, b] using ha
  have hgap : ¬ ∃ x, A *ᵥ x ≤ b := by
    rintro ⟨x, hx⟩
    exact hinfeasible ⟨x, fun j => by rw [hdecomp]; exact sub_nonpos.mpr (hx j)⟩
  obtain ⟨w, hw⟩ := (farkas_lemma_linear_inequalities A b).1 hgap
  refine ⟨w, hw.nonneg, -(w ⬝ᵥ b), neg_pos.mpr hw.negative_rhs, fun x => le_of_eq ?_⟩
  have hzero : w ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, hw.annihilates, zero_dotProduct]
  simp only [hdecomp, mul_sub, Finset.sum_sub_distrib]
  change -(w ⬝ᵥ b) = w ⬝ᵥ (A *ᵥ x) - w ⬝ᵥ b
  rw [hzero, zero_sub]
