/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Environment
public import ReasLib.Probability.RandomWalk.ConductanceTransition

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Conductances for a walk in an integer environment

Each edge between consecutive integers receives the reciprocal of a product of
left-to-right transition odds. The products are taken from the origin in the
appropriate direction, so the ratio of adjacent edge weights recovers the local odds.

For an elliptic environment these symmetric weights are positive and finite on
nearest-neighbor edges. Normalizing by the total outgoing weight recovers the
environment's transition matrix, and the resulting walk is irreducible.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {W : RandomEnvironment}

/-- The reversible edge conductance attached to the edge `{x, x + 1}` of the environment `W`.
For `x ≥ 0` it is the reciprocal of the prefix product `∏_{k=0}^x ρ(k)`, while for `x < 0` it is
the reciprocal of `∏_{k=x+1}^{-1} ρ(k)⁻¹`. -/
@[expose] def randomEnvironmentEdgeConductance (W : RandomEnvironment) (x : ℤ) : ℝ≥0∞ :=
  if 0 ≤ x then
    (randomEnvironmentRightSeriesTerm W x.toNat)⁻¹
  else
    (randomEnvironmentLeftSeriesTerm W (Int.natAbs (x + 1)))⁻¹

/-- The nearest-neighbor conductance family on `ℤ` derived from the environment `W`: the edge
`{x, x + 1}` carries the conductance `randomEnvironmentEdgeConductance W x`. -/
@[expose] def randomEnvironmentConductance (W : RandomEnvironment) : ℤ → ℤ → ℝ≥0∞ :=
  fun x y ↦
    if y = x + 1 then
      randomEnvironmentEdgeConductance W x
    else if y = x - 1 then
      randomEnvironmentEdgeConductance W (x - 1)
    else
      0

/-- Evaluating the environment-derived conductance family gives the two adjacent edge weights. -/
@[simp]
theorem randomEnvironmentConductance_apply (W : RandomEnvironment) (x y : ℤ) :
    randomEnvironmentConductance W x y =
      if y = x + 1 then
        randomEnvironmentEdgeConductance W x
      else if y = x - 1 then
        randomEnvironmentEdgeConductance W (x - 1)
      else
        0 := rfl

/-- On the negative ray, the bridge edge conductance is exactly the
inverse of the corresponding leftward Solomon product. -/
@[simp]
theorem randomEnvironmentEdgeConductance_negSucc (W : RandomEnvironment) (n : ℕ) :
    randomEnvironmentEdgeConductance W (Int.negSucc n) =
      (randomEnvironmentLeftSeriesTerm W n)⁻¹ := by
  -- Proof comment: `Int.negSucc n + 1 = -n`, so the negative-ray branch of the definition uses
  -- precisely the left-series truncation indexed by `n`.
  have hnatAbs : Int.natAbs (Int.negSucc n + 1) = n := by
    have hneg : (Int.negSucc n : ℤ) + 1 = -((n : ℤ)) := by simp
    rw [hneg]
    simp
  rw [randomEnvironmentEdgeConductance, ite_eq_right (by simp)]
  rw [hnatAbs]

/-- Ellipticity makes every bridge edge conductance strictly positive. -/
theorem randomEnvironmentEdgeConductance_pos (hW : W.IsElliptic) (x : ℤ) :
    0 < randomEnvironmentEdgeConductance W x := by
  by_cases hx : 0 ≤ x
  · -- Proof comment: on the nonnegative ray, the conductance is the inverse of a finite
    -- right-series prefix product.
    rw [randomEnvironmentEdgeConductance, ite_eq_left hx]
    exact (ENNReal.inv_pos).2 (randomEnvironmentRightSeriesTerm_ne_top hW x.toNat)
  · -- Proof comment: on the negative ray, first rewrite `x` as `Int.negSucc n` and then use the
    -- finite left-series normal form.
    have hx' : x < 0 := lt_of_not_ge hx
    rcases Int.eq_negSucc_of_lt_zero hx' with ⟨n, rfl⟩
    rw [randomEnvironmentEdgeConductance_negSucc]
    exact (ENNReal.inv_pos).2 (randomEnvironmentLeftSeriesTerm_ne_top hW n)

/-- Ellipticity keeps every bridge edge conductance finite. -/
theorem randomEnvironmentEdgeConductance_ne_top (hW : W.IsElliptic) (x : ℤ) :
    randomEnvironmentEdgeConductance W x ≠ ∞ := by
  by_cases hx : 0 ≤ x
  · -- Proof comment: on the nonnegative ray, finiteness of the inverse is equivalent to
    -- nonvanishing of the underlying right-series prefix product.
    rw [randomEnvironmentEdgeConductance, ite_eq_left hx]
    exact (ENNReal.inv_ne_top).2 (ne_of_gt (randomEnvironmentRightSeriesTerm_pos hW x.toNat))
  · -- Proof comment: on the negative ray, the same argument uses the left-series normal form.
    have hx' : x < 0 := lt_of_not_ge hx
    rcases Int.eq_negSucc_of_lt_zero hx' with ⟨n, rfl⟩
    rw [randomEnvironmentEdgeConductance_negSucc]
    exact (ENNReal.inv_ne_top).2 (ne_of_gt (randomEnvironmentLeftSeriesTerm_pos hW n))

/-- The bridge row weight at `x` is the sum of the two adjacent edge
conductances. -/
theorem randomEnvironmentConductance_vertexWeight (W : RandomEnvironment) (x : ℤ) :
    conductance (randomEnvironmentConductance W) x =
      randomEnvironmentEdgeConductance W (x - 1) + randomEnvironmentEdgeConductance W x := by
  classical
  -- The row of `x` is supported exactly on the two neighbors `x ± 1`.
  have hsupport :
      ∀ y ∉ ({x + 1, x - 1} : Finset ℤ), randomEnvironmentConductance W x y = 0 := by
    intro y hy
    have hy_right : y ≠ x + 1 := by
      intro hy'
      exact hy (by simp [hy'])
    have hy_left : y ≠ x - 1 := by
      intro hy'
      exact hy (by simp [hy'])
    simp [randomEnvironmentConductance, hy_right, hy_left]
  rw [conductance, tsum_eq_sum hsupport]
  have hneq : x + 1 ≠ x - 1 := by
    omega
  have hneq' : x - 1 ≠ x + 1 := by
    omega
  simp [randomEnvironmentConductance, hneq, hneq', add_comm]

/-- Neighboring bridge edge conductances differ by the local Solomon
ratio `ρ[W](x)`. -/
theorem randomEnvironmentEdgeConductance_ratio
    (hW : W.IsElliptic) (x : ℤ) :
    randomEnvironmentEdgeConductance W (x - 1) =
      ρ[W](x) * randomEnvironmentEdgeConductance W x := by
  by_cases hx0 : x = 0
  · -- Proof comment: at the origin, the left edge has conductance `1`, while the right edge is
    -- `ρ[W](0)⁻¹`, so the ratio identity is exactly `ρ * ρ⁻¹ = 1`.
    subst hx0
    have hratio_ne_zero : ρ[W]((0 : ℤ)) ≠ 0 := ne_of_gt (randomEnvironmentRatio_pos hW 0)
    have hratio_ne_top : ρ[W]((0 : ℤ)) ≠ ∞ := randomEnvironmentRatio_ne_top hW 0
    rw [show (0 : ℤ) - 1 = Int.negSucc 0 by decide, randomEnvironmentEdgeConductance_negSucc,
      randomEnvironmentEdgeConductance, ite_eq_left le_rfl]
    simpa [randomEnvironmentLeftSeriesTerm, randomEnvironmentRightSeriesTerm] using
      (ENNReal.mul_inv_cancel hratio_ne_zero hratio_ne_top).symm
  · by_cases hxpos : 0 < x
    · -- Proof comment: on the positive ray, rewrite `x = n + 1`, expand the successor product,
      -- and cancel the new ratio factor.
      obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hxpos
      have hterm_ne_zero : randomEnvironmentRightSeriesTerm W n ≠ 0 :=
        ne_of_gt (randomEnvironmentRightSeriesTerm_pos hW n)
      have hterm_ne_top : randomEnvironmentRightSeriesTerm W n ≠ ∞ :=
        randomEnvironmentRightSeriesTerm_ne_top hW n
      have hratio_ne_zero : ρ[W]((n : ℤ) + 1) ≠ 0 :=
        ne_of_gt (randomEnvironmentRatio_pos hW ((n : ℤ) + 1))
      have hratio_ne_top : ρ[W]((n : ℤ) + 1) ≠ ∞ :=
        randomEnvironmentRatio_ne_top hW ((n : ℤ) + 1)
      have hxminus : ((n : ℤ) + 1) - 1 = n := by omega
      rw [hxminus, randomEnvironmentEdgeConductance,
        ite_eq_left (show 0 ≤ (n : ℤ) by exact_mod_cast Nat.zero_le n)]
      rw [randomEnvironmentEdgeConductance, ite_eq_left (show 0 ≤ (n : ℤ) + 1 by positivity)]
      calc
        (randomEnvironmentRightSeriesTerm W n)⁻¹
            = (randomEnvironmentRightSeriesTerm W n)⁻¹ *
                (ρ[W]((n : ℤ) + 1) * ρ[W]((n : ℤ) + 1)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel hratio_ne_zero hratio_ne_top, mul_one]
        _ = ρ[W]((n : ℤ) + 1) *
              ((randomEnvironmentRightSeriesTerm W n)⁻¹ * ρ[W]((n : ℤ) + 1)⁻¹) := by
                ac_rfl
        _ = ρ[W]((n : ℤ) + 1) *
              (randomEnvironmentRightSeriesTerm W (n + 1))⁻¹ := by
                rw [randomEnvironmentRightSeriesTerm_succ,
                  ENNReal.mul_inv (Or.inl hterm_ne_zero) (Or.inl hterm_ne_top)]
    · -- Proof comment: on the negative ray, rewrite `x = Int.negSucc n`, expand the left-series
      -- successor, and invert the added inverse-ratio factor.
      have hxneg : x < 0 := lt_of_not_ge (by omega)
      rcases Int.eq_negSucc_of_lt_zero hxneg with ⟨n, rfl⟩
      have hleft_ne_zero : randomEnvironmentLeftSeriesTerm W n ≠ 0 :=
        ne_of_gt (randomEnvironmentLeftSeriesTerm_pos hW n)
      have hleft_ne_top : randomEnvironmentLeftSeriesTerm W n ≠ ∞ :=
        randomEnvironmentLeftSeriesTerm_ne_top hW n
      rw [show (Int.negSucc n : ℤ) - 1 = Int.negSucc (n + 1) by rfl,
        randomEnvironmentEdgeConductance_negSucc, randomEnvironmentEdgeConductance_negSucc]
      calc
        (randomEnvironmentLeftSeriesTerm W (n + 1))⁻¹
            = ((randomEnvironmentLeftSeriesTerm W n) *
                (ρ[W](Int.negSucc n))⁻¹)⁻¹ := by
                  rw [randomEnvironmentLeftSeriesTerm_succ]
                  have hindex : (-((n : ℤ) + 1) : ℤ) = Int.negSucc n := by omega
                  rw [hindex]
        _ = (randomEnvironmentLeftSeriesTerm W n)⁻¹ *
              ((ρ[W](Int.negSucc n))⁻¹)⁻¹ := by
                rw [ENNReal.mul_inv (Or.inl hleft_ne_zero) (Or.inl hleft_ne_top)]
        _ = (randomEnvironmentLeftSeriesTerm W n)⁻¹ * ρ[W](Int.negSucc n) := by
              simp
        _ = ρ[W](Int.negSucc n) * (randomEnvironmentLeftSeriesTerm W n)⁻¹ := by
              ac_rfl

/-- For an environment with positive left- and right-jump probabilities, the normalized conductance
walk associated to `randomEnvironmentConductance W` has transition matrix equal to the
environment transition matrix `randomEnvironmentTransitionMatrix W`. -/
theorem randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix
    (hW : W.IsElliptic)
    (x y : ℤ) :
    randomEnvironmentTransitionMatrix W x y =
      conductanceTransitionMatrix (randomEnvironmentConductance W) x y := by
  have hden_pos : 0 < conductance (randomEnvironmentConductance W) x := by
    -- Proof comment: the row weight contains the positive right edge conductance at `x`.
    rw [randomEnvironmentConductance_vertexWeight]
    exact lt_of_lt_of_le (randomEnvironmentEdgeConductance_pos hW x)
      (le_add_of_nonneg_left (zero_le))
  have hden_ne_zero : conductance (randomEnvironmentConductance W) x ≠ 0 := ne_of_gt hden_pos
  have hden_ne_top : conductance (randomEnvironmentConductance W) x ≠ ∞ := by
    -- Proof comment: both adjacent bridge edge conductances are finite, so their sum is finite.
    rw [randomEnvironmentConductance_vertexWeight]
    exact (ENNReal.add_ne_top).2 ⟨randomEnvironmentEdgeConductance_ne_top hW (x - 1),
      randomEnvironmentEdgeConductance_ne_top hW x⟩
  by_cases hy_right : y = x + 1
  · subst hy_right
    have hprob : (W.rightJumpProb x : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast W.rightJumpProb_le_one x
    have hsum : ((1 : ℝ≥0∞) - W.rightJumpProb x) + W.rightJumpProb x = 1 := by
      simpa [add_comm] using (add_tsub_cancel_of_le hprob : W.rightJumpProb x + ((1 : ℝ≥0∞) - W.rightJumpProb x) = 1)
    have hmul :
        conductance (randomEnvironmentConductance W) x * W.rightJumpProb x =
          randomEnvironmentEdgeConductance W x := by
      calc
        conductance (randomEnvironmentConductance W) x * W.rightJumpProb x
            = (randomEnvironmentEdgeConductance W (x - 1) +
                randomEnvironmentEdgeConductance W x) * W.rightJumpProb x := by
                  rw [randomEnvironmentConductance_vertexWeight]
        _ = randomEnvironmentEdgeConductance W (x - 1) * W.rightJumpProb x +
              randomEnvironmentEdgeConductance W x * W.rightJumpProb x := by
                rw [add_mul]
        _ = (ρ[W](x) * randomEnvironmentEdgeConductance W x) * W.rightJumpProb x +
              randomEnvironmentEdgeConductance W x * W.rightJumpProb x := by
                rw [randomEnvironmentEdgeConductance_ratio hW x]
        _ = (ρ[W](x) * W.rightJumpProb x) * randomEnvironmentEdgeConductance W x +
              W.rightJumpProb x * randomEnvironmentEdgeConductance W x := by
                ac_rfl
        _ = ((1 : ℝ≥0∞) - W.rightJumpProb x) * randomEnvironmentEdgeConductance W x +
              W.rightJumpProb x * randomEnvironmentEdgeConductance W x := by
                rw [randomEnvironmentRatio_mul_rightJumpProb hW x]
        _ = (((1 : ℝ≥0∞) - W.rightJumpProb x) + W.rightJumpProb x) *
              randomEnvironmentEdgeConductance W x := by
                rw [add_mul]
        _ = randomEnvironmentEdgeConductance W x := by
              rw [hsum, one_mul]
    rw [randomEnvironmentTransitionMatrix_right, conductanceTransitionMatrix_apply,
      randomEnvironmentConductance, ite_eq_left rfl]
    have hdiv :
        randomEnvironmentEdgeConductance W x /
            conductance (randomEnvironmentConductance W) x =
          W.rightJumpProb x / 1 := by
      exact
        (ENNReal.div_eq_div_iff
          (by simp) (by simp) hden_ne_zero hden_ne_top).2
          (by simpa [one_mul] using hmul.symm)
    simpa using hdiv.symm
  · by_cases hy_left : y = x - 1
    · subst hy_left
      have hprob : (W.rightJumpProb x : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast W.rightJumpProb_le_one x
      have hsum : ((1 : ℝ≥0∞) - W.rightJumpProb x) + W.rightJumpProb x = 1 := by
        simpa [add_comm] using (add_tsub_cancel_of_le hprob : W.rightJumpProb x + ((1 : ℝ≥0∞) - W.rightJumpProb x) = 1)
      have hmulRight :
          conductance (randomEnvironmentConductance W) x * W.rightJumpProb x =
            randomEnvironmentEdgeConductance W x := by
        calc
          conductance (randomEnvironmentConductance W) x * W.rightJumpProb x
              = (randomEnvironmentEdgeConductance W (x - 1) +
                  randomEnvironmentEdgeConductance W x) * W.rightJumpProb x := by
                    rw [randomEnvironmentConductance_vertexWeight]
          _ = randomEnvironmentEdgeConductance W (x - 1) * W.rightJumpProb x +
                randomEnvironmentEdgeConductance W x * W.rightJumpProb x := by
                  rw [add_mul]
          _ = (ρ[W](x) * randomEnvironmentEdgeConductance W x) * W.rightJumpProb x +
                randomEnvironmentEdgeConductance W x * W.rightJumpProb x := by
                  rw [randomEnvironmentEdgeConductance_ratio hW x]
          _ = (ρ[W](x) * W.rightJumpProb x) * randomEnvironmentEdgeConductance W x +
                W.rightJumpProb x * randomEnvironmentEdgeConductance W x := by
                  ac_rfl
          _ = ((1 : ℝ≥0∞) - W.rightJumpProb x) * randomEnvironmentEdgeConductance W x +
                W.rightJumpProb x * randomEnvironmentEdgeConductance W x := by
                  rw [randomEnvironmentRatio_mul_rightJumpProb hW x]
          _ = (((1 : ℝ≥0∞) - W.rightJumpProb x) + W.rightJumpProb x) *
                randomEnvironmentEdgeConductance W x := by
                  rw [add_mul]
          _ = randomEnvironmentEdgeConductance W x := by
                rw [hsum, one_mul]
      have hmul :
          conductance (randomEnvironmentConductance W) x *
              ((1 : ℝ≥0∞) - W.rightJumpProb x) =
            randomEnvironmentEdgeConductance W (x - 1) := by
        calc
          conductance (randomEnvironmentConductance W) x *
              ((1 : ℝ≥0∞) - W.rightJumpProb x)
              = conductance (randomEnvironmentConductance W) x *
                  (ρ[W](x) * W.rightJumpProb x) := by
                    rw [randomEnvironmentRatio_mul_rightJumpProb hW x]
          _ = ρ[W](x) * (conductance (randomEnvironmentConductance W) x * W.rightJumpProb x) := by
                ac_rfl
          _ = ρ[W](x) * randomEnvironmentEdgeConductance W x := by rw [hmulRight]
          _ = randomEnvironmentEdgeConductance W (x - 1) := by
                rw [randomEnvironmentEdgeConductance_ratio hW x]
      rw [randomEnvironmentTransitionMatrix_left, conductanceTransitionMatrix_apply,
        randomEnvironmentConductance, ite_eq_right hy_right]
      have hdiv :
          randomEnvironmentEdgeConductance W (x - 1) /
              conductance (randomEnvironmentConductance W) x =
            ((1 : ℝ≥0∞) - W.rightJumpProb x) / 1 := by
        exact
          (ENNReal.div_eq_div_iff
            (by simp) (by simp) hden_ne_zero hden_ne_top).2
            (by simpa [one_mul] using hmul.symm)
      simpa using hdiv.symm
    · -- Proof comment: away from the two neighbors `x ± 1`, both kernels assign zero mass.
      simp [randomEnvironmentTransitionMatrix, conductanceTransitionMatrix_apply,
        randomEnvironmentConductance, hy_right, hy_left]

/-- The bridge conductance family is symmetric because each unoriented
nearest-neighbor edge `{x, x + 1}` carries the same weight from both incident vertices. -/
theorem randomEnvironmentConductance_symmetric (W : RandomEnvironment) (x y : ℤ) :
    randomEnvironmentConductance W x y = randomEnvironmentConductance W y x := by
  by_cases hy_right : y = x + 1
  · -- Proof comment: if `y = x + 1`, the reverse edge is the left-neighbor branch at `y`.
    have hyx_right : x ≠ y + 1 := by
      omega
    have hyx_left : x = y - 1 := by
      omega
    rw [randomEnvironmentConductance, ite_eq_left hy_right]
    rw [randomEnvironmentConductance, ite_eq_right hyx_right, ite_eq_left hyx_left]
    simpa [hy_right]
  · by_cases hy_left : y = x - 1
    · -- Proof comment: if `y = x - 1`, the reverse edge is the right-neighbor branch at `y`.
      have hyx_right : x = y + 1 := by
        omega
      rw [randomEnvironmentConductance, ite_eq_right hy_right, ite_eq_left hy_left]
      rw [randomEnvironmentConductance, ite_eq_left hyx_right]
      simpa [hy_left]
    · -- Proof comment: away from nearest neighbors, both directed edge weights vanish.
      have hyx_right : x ≠ y + 1 := by
        intro hyx_right
        exact hy_left (by omega)
      have hyx_left : x ≠ y - 1 := by
        intro hyx_left
        exact hy_right (by omega)
      rw [randomEnvironmentConductance, ite_eq_right hy_right, ite_eq_right hy_left]
      rw [randomEnvironmentConductance, ite_eq_right hyx_right, ite_eq_right hyx_left]

/-- Every row weight of the bridge conductance network is positive in an
elliptic environment. -/
theorem randomEnvironmentConductance_vertexWeight_pos
    (hW : W.IsElliptic) (x : ℤ) :
    0 < conductance (randomEnvironmentConductance W) x := by
  -- Proof comment: the row weight is the sum of the two positive adjacent edge conductances.
  rw [randomEnvironmentConductance_vertexWeight]
  exact lt_of_lt_of_le (randomEnvironmentEdgeConductance_pos hW x)
    (le_add_of_nonneg_left (zero_le))

/-- Every row weight of the bridge conductance network is finite in an
elliptic environment. -/
theorem randomEnvironmentConductance_vertexWeight_lt_top
    (hW : W.IsElliptic) (x : ℤ) :
    conductance (randomEnvironmentConductance W) x < ∞ := by
  -- Proof comment: each row is the sum of two finite adjacent edge conductances.
  rw [randomEnvironmentConductance_vertexWeight]
  rw [lt_top_iff_ne_top]
  exact (ENNReal.add_ne_top).2
    ⟨randomEnvironmentEdgeConductance_ne_top hW (x - 1),
      randomEnvironmentEdgeConductance_ne_top hW x⟩

/-- The normalized conductances of an elliptic environment define a random walk with weights. -/
theorem randomEnvironmentConductance_isRandomWalkWithWeights
    (hW : W.IsElliptic) :
    IsRandomWalkWithWeights
      (conductanceTransitionMatrix (randomEnvironmentConductance W))
      (randomEnvironmentConductance W) :=
  conductanceTransitionMatrix_isRandomWalkWithWeights
    (randomEnvironmentConductance_symmetric W)
    (randomEnvironmentConductance_vertexWeight_lt_top hW)
    (randomEnvironmentConductance_vertexWeight_pos hW)

/-- Ellipticity identifies the same environment walk with a realization of the normalized
conductance kernel. -/
theorem isMarkovProcessRealization_randomEnvironmentConductance
    {P : ℤ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℤ}
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (hW : W.IsElliptic) :
    IsMarkovProcessRealization
      (fun n : ℕ ↦
        discreteMatrixKernel (conductanceTransitionMatrix (randomEnvironmentConductance W)) ^ n)
      P X := by
  have htransition :
      randomEnvironmentTransitionMatrix W =
        conductanceTransitionMatrix (randomEnvironmentConductance W) := by
    funext x y
    exact randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix hW x y
  simpa [htransition] using
    (inferInstance :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X)

/-- The environment-derived conductance walk on `ℤ` is irreducible,
because its transition matrix agrees with the elliptic RWRE kernel. -/
theorem randomEnvironmentConductance_irreducible
    (hW : W.IsElliptic) :
    Kernel.IsIrreducible (Measure.count : Measure ℤ)
      (discreteMatrixKernel
        (conductanceTransitionMatrix (randomEnvironmentConductance W))) := by
  -- Proof comment: transport the monotone-path irreducibility of the RWRE kernel through the
  -- already proved equality of the two transition matrices.
  have htransition :
      randomEnvironmentTransitionMatrix W =
        conductanceTransitionMatrix (randomEnvironmentConductance W) := by
    funext x y
    exact randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix hW x y
  simpa [htransition] using randomEnvironmentKernel_isIrreducible hW

end ProbabilityTheory
