/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Approximating vectors by integer combinations of a basis

Rounding each coordinate in a finite basis of a real normed space gives an
integer combination at distance at most half the sum of the basis vector norms.
If the integer span of a basis of size `n > 0` avoids a closed unit ball,
some basis vector has norm greater than `2 / n`.
-/

public section

open scoped BigOperators

/-- Rounding the basis coordinates of `u` gives an integer combination within half the sum of the
basis vector norms. -/
theorem Module.Basis.exists_intCombination_norm_sub_le_half_sum_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ}
    (b : Basis (Fin n) ℝ E)
    (u : E) :
    ∃ z : Fin n → ℤ,
      ‖u - ∑ i, (z i : ℝ) • b i‖ ≤ (1 / 2 : ℝ) * ∑ i, ‖b i‖ := by
  let z : Fin n → ℤ := fun i ↦ round (b.repr u i)
  refine ⟨z, ?_⟩
  have hdecomp :
      u - ∑ i, (z i : ℝ) • b i =
        ∑ i, (b.repr u i - (z i : ℝ)) • b i := by
    calc
      u - ∑ i, (z i : ℝ) • b i =
          (∑ i, b.repr u i • b i) - ∑ i, (z i : ℝ) • b i := by
            rw [b.sum_repr u]
      _ = ∑ i, (b.repr u i - (z i : ℝ)) • b i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [sub_smul]
  calc
    ‖u - ∑ i, (z i : ℝ) • b i‖ =
        ‖∑ i, (b.repr u i - (z i : ℝ)) • b i‖ := congrArg norm hdecomp
    _ ≤ ∑ i, ‖(b.repr u i - (z i : ℝ)) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr u i - (z i : ℝ)| * ‖b i‖ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖b i‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by simpa [z] using abs_sub_round (b.repr u i))
        (norm_nonneg _)
    _ = (1 / 2 : ℝ) * ∑ i, ‖b i‖ := by rw [Finset.mul_sum]

/-- If all integer combinations of a basis of size `n ≠ 0` avoid the closed unit ball centered at
`u`, some basis vector has norm strictly greater than `2 / n`. -/
theorem Module.Basis.exists_two_lt_card_mul_norm_of_avoidance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ}
    (b : Basis (Fin n) ℝ E)
    (u : E)
    (hn : n ≠ 0)
    (havoid : ∀ z : Fin n → ℤ, 1 < ‖(∑ i, (z i : ℝ) • b i) - u‖) :
    ∃ i : Fin n, 2 < (n : ℝ) * ‖b i‖ := by
  rcases Module.Basis.exists_intCombination_norm_sub_le_half_sum_norm b u with ⟨z, hz⟩
  have hdist :
      ‖(∑ i, (z i : ℝ) • b i) - u‖ =
        ‖u - ∑ i, (z i : ℝ) • b i‖ := by
    rw [← norm_neg]
    congr 1
    simp
  have htwo_lt_sum : 2 < ∑ i, ‖b i‖ := by
    have hfar := havoid z
    rw [hdist] at hfar
    nlinarith
  by_contra hlong
  push Not at hlong
  have hsum :
      ∑ i : Fin n, (n : ℝ) * ‖b i‖ ≤ ∑ _i : Fin n, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ hlong i
  have hscaled :
      (n : ℝ) * ∑ i, ‖b i‖ ≤ (n : ℝ) * 2 := by
    simpa [Finset.mul_sum] using hsum
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsum_le : ∑ i, ‖b i‖ ≤ 2 := le_of_mul_le_mul_left hscaled hn_pos
  exact (not_lt_of_ge hsum_le) htwo_lt_sum
