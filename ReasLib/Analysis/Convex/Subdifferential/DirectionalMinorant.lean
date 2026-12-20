/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.LinearAlgebra.Matrix.Dual

/-!
# Supporting slopes as directional minorants

A supporting functional at a finite point bounds every positive-step directional
difference quotient from below. For a convex function on a Euclidean coordinate
space, the supporting functionals are precisely the linear minorants of the upper
directional derivative. The dot-product identification gives the same criterion
for vectors. At zero, a negative supporting slope is equivalent to a linear
penalty that makes zero a global minimizer.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

@[expose] public section

open scoped Topology Pointwise

/-- A subgradient gives a lower bound on every positive directional
difference quotient. -/
lemma SatisfiesSubgradientInequality.le_directionalQuotient {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (xStar : Module.Dual ℝ (Fin n → ℝ))
    (hg : SatisfiesSubgradientInequality f x xStar)
    (y : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ((xStar y : ℝ) : EReal) ≤ directionalDifferenceQuotientAt f x y t := by
  let z : Fin n → ℝ := x + t • y
  have hnumerator :
      ((xStar (t • y) : ℝ) : EReal) ≤ f z - f x := by
    -- Repackage the subgradient inequality as a bound on the finite-difference numerator.
    exact
      (EReal.le_sub_iff_add_le (a := ((xStar (t • y) : ℝ) : EReal)) (b := f x) (c := f z)
        (Or.inl hx.2) (Or.inl hx.1)).2
        (by
          simpa [z, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hg z)
  have ht_nonneg_ereal : (0 : EReal) ≤ (t : EReal) := by
    exact_mod_cast le_of_lt ht
  have ht_ne_zero_ereal : (t : EReal) ≠ 0 := by
    exact_mod_cast ht.ne'
  have hdiv :=
    (EReal.monotone_div_right_of_nonneg (b := (t : EReal)) ht_nonneg_ereal) hnumerator
  have hscale :
      (((xStar (t • y) : ℝ) : EReal) / (t : EReal)) = ((xStar y : ℝ) : EReal) := by
    have hdiv_eq :=
      (EReal.div_eq_iff (a := ((xStar y : ℝ) : EReal)) (b := (t : EReal))
        (c := ((xStar (t • y) : ℝ) : EReal)) (by simp) (by simp) ht_ne_zero_ereal)
    refine hdiv_eq.2 ?_
    simp [mul_comm]
  -- Divide by the positive step length to obtain the quotient bound.
  calc
    ((xStar y : ℝ) : EReal) =
        (((xStar (t • y) : ℝ) : EReal) / (t : EReal)) := hscale.symm
    _ ≤ directionalDifferenceQuotientAt f x y t := by
      simpa [directionalDifferenceQuotientAt, z] using hdiv

/-- Subgradients are exactly the dual linear minorants of the upper
directional derivative. -/
lemma satisfiesSubgradientInequality_iff_le_upperDirectionalDerivative {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    SatisfiesSubgradientInequality f x xStar ↔
      ∀ y : Fin n → ℝ, ((xStar y : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := by
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨hdir, _hpos, _hconv, _hzero, _hsymm⟩
  constructor
  · intro hg y
    rcases hdir y with ⟨_hmono, _htend, hsInfEq⟩
    rw [hsInfEq]
    have hone_pos : 0 < (1 : ℝ) := by norm_num
    have hquot_nonempty :
        ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t).Nonempty := by
      refine ⟨directionalDifferenceQuotientAt f x y 1, ?_⟩
      exact ⟨1, hone_pos, rfl⟩
    -- The quotient lower bounds pass to the infimum formula for `f'(x; y)`.
    refine le_csInf hquot_nonempty ?_
    intro q hq
    rcases hq with ⟨t, ht, rfl⟩
    exact
      SatisfiesSubgradientInequality.le_directionalQuotient
        f x hx xStar hg y ht
  · intro hminor z
    let y : Fin n → ℝ := z - x
    rcases hdir y with ⟨_hmono, _htend, hsInfEq⟩
    have hy_le :
        ((xStar y : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := hminor y
    have hquot_bdd :
        BddBelow ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t) := by
      refine ⟨⊥, ?_⟩
      intro q hq
      simp
    have hone_pos : 0 < (1 : ℝ) := by norm_num
    have hy_le_quot :
        ((xStar y : ℝ) : EReal) ≤ directionalDifferenceQuotientAt f x y 1 := by
      rw [hsInfEq] at hy_le
      have hsInf_le :
          sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t) ≤
            directionalDifferenceQuotientAt f x y 1 := by
        exact csInf_le hquot_bdd ⟨1, hone_pos, rfl⟩
      exact le_trans hy_le hsInf_le
    have hstep :
        ((xStar (z - x) : ℝ) : EReal) ≤ f z - f x := by
      -- Evaluating the difference quotient at `t = 1` recovers the textbook subgradient inequality.
      simpa [directionalDifferenceQuotientAt, y, one_smul, sub_eq_add_neg, add_assoc,
        add_left_comm, add_comm] using hy_le_quot
    have hadd :
        ((xStar (z - x) : ℝ) : EReal) + f x ≤ f z :=
      (EReal.le_sub_iff_add_le (a := ((xStar (z - x) : ℝ) : EReal)) (b := f x) (c := f z)
        (Or.inl hx.2) (Or.inl hx.1)).1 hstep
    simpa [add_comm, add_left_comm, add_assoc] using hadd

/-- Under the Euclidean identification, the subgradients are exactly the vectors whose
dot products lie below the upper directional derivative. -/
lemma mem_coordinate_slopeSet_iff_le_upperDirectionalDerivative {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (v : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x ↔
      ∀ y : Fin n → ℝ, ((dotProduct y v : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := by
  -- Translate the dual statement back to vectors using `dotProductEquiv`.
  rw [mem_subgradientInequalitySet]
  simpa [dotProduct_comm] using
    (satisfiesSubgradientInequality_iff_le_upperDirectionalDerivative
      f hf x hx (dotProductEquiv ℝ (Fin n) v))

/-- In coordinates, a negative supporting slope at zero is the sign convention
for a linear penalty that makes zero a global minimizer. -/
theorem ERealFunction.neg_mem_supportingSlopesAtZero_iff
    {m : ℕ} (h : (Fin m → ℝ) → EReal) (uStar : Fin m → ℝ) :
    (-uStar) ∈ ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet h 0) ↔
      ∀ u : Fin m → ℝ, h u + ((dotProduct uStar u : ℝ) : EReal) ≥ h 0 := by
  simpa only [Set.mem_preimage, map_neg, dotProductEquiv_apply_apply] using
    ERealFunction.neg_mem_subgradientInequalitySet_zero_iff h (dotProductEquiv ℝ (Fin m) uStar)
