/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Convergence
public import ReasLib.Probability.GeneratingFunction
public import Mathlib.Data.List.TFAE
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Convergence of probability generating functions

For probability laws on the natural numbers, convergence of every
singleton mass and convergence on every subset are equivalent to
pointwise convergence of the generating functions on `[0, 1]`. It also
suffices to have pointwise convergence to the target generating function
on one interval `[0, η)` with `0 < η < 1`. The proof of this last
implication recovers the coefficients successively by splitting off
initial terms and estimating the remaining tail near zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PMF

/-- Convergence of the probability generating functions on the whole unit interval `[0,1]`. -/
@[expose]
def PGFConvergesOnUnitInterval
    (μn : ℕ → PMF ℕ) (μ : PMF ℕ) : Prop :=
  ∀ z : Set.Icc (0 : ℝ) 1,
    Tendsto (fun n ↦ probabilityGeneratingFunctionReal (μn n) z) atTop
      (𝓝 (probabilityGeneratingFunctionReal μ z))

/-- The pgfs converge on `[0,1]` exactly when their defining power series converge pointwise
there. -/
theorem pgfConvergesOnUnitInterval_iff
    (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    PGFConvergesOnUnitInterval μn μ ↔
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n ↦ ∑' k : ℕ, ((μn n) k).toReal * z ^ k) atTop
          (𝓝 (∑' k : ℕ, (μ k).toReal * z ^ k)) := by
  constructor
  · intro h z hz
    simpa [probabilityGeneratingFunctionReal_apply] using h ⟨z, hz⟩
  · intro h z
    simpa [probabilityGeneratingFunctionReal_apply] using h z z.2

/-- Convergence of the probability generating functions on some initial interval `[0,η)` with
`η ∈ (0,1)`. -/
@[expose]
def PGFConvergesOnInitialInterval
    (μn : ℕ → PMF ℕ) (μ : PMF ℕ) : Prop :=
  ∃ η ∈ Set.Ioo (0 : ℝ) 1,
    ∀ z ∈ Set.Ico (0 : ℝ) η,
      Tendsto (fun n ↦ probabilityGeneratingFunctionReal (μn n) z) atTop
        (𝓝 (probabilityGeneratingFunctionReal μ z))

/-- Convergence of the pgfs on some `[0,η)` means pointwise convergence of their defining power
series on that interval. -/
theorem pgfConvergesOnInitialInterval_iff
    (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    PGFConvergesOnInitialInterval μn μ ↔
      ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ Set.Ico (0 : ℝ) η,
          Tendsto (fun n ↦ ∑' k : ℕ, ((μn n) k).toReal * z ^ k) atTop
            (𝓝 (∑' k : ℕ, (μ k).toReal * z ^ k)) := by
  simp [PGFConvergesOnInitialInterval,
    probabilityGeneratingFunctionReal_apply]

/-- The pgf series is summable on `[0,1)` because the coefficients are
dominated by the mass series. -/
theorem summable_pgf (p : PMF ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun t : ℕ ↦ (p t).toReal * z ^ t) := by
  -- Each weighted term is nonnegative and bounded by the corresponding singleton mass.
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz0 _)) ?_
    (ENNReal.summable_toReal p.tsum_coe_ne_top)
  intro t
  have hzpow_le_one : z ^ t ≤ 1 := pow_le_one₀ hz0 hz1.le
  have hp_nonneg : 0 ≤ (p t).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- The shifted singleton masses form a summable series. -/
private theorem shifted_mass_summable (p : PMF ℕ) (k : ℕ) :
    Summable (fun t : ℕ ↦ (p (t + k)).toReal) := by
  -- A shifted subseries of the summable full mass series is summable.
  have hk : Function.Injective (fun t : ℕ ↦ t + k) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  exact (ENNReal.summable_toReal p.tsum_coe_ne_top).comp_injective hk

/-- Every shifted residual pgf series is summable on `[0,1)`. -/
private theorem shifted_residual_summable (p : PMF ℕ) (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun t : ℕ ↦ (p (t + k)).toReal * z ^ t) := by
  -- The shifted weighted terms are dominated by the shifted mass series.
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz0 _)) ?_
    (shifted_mass_summable p k)
  intro t
  have hzpow_le_one : z ^ t ≤ 1 := pow_le_one₀ hz0 hz1.le
  have hp_nonneg : 0 ≤ (p (t + k)).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Splitting the pgf at index `k` isolates the residual power series. -/
theorem pgf_series_split_at (p : PMF ℕ) (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' t : ℕ, (p t).toReal * z ^ t) =
      (∑ j ∈ Finset.range k, (p j).toReal * z ^ j) +
        z ^ k * (∑' t : ℕ, (p (t + k)).toReal * z ^ t) := by
  -- Split the series at `k` and factor the common power `z ^ k` out of the tail.
  have hsplit :
      (∑ j ∈ Finset.range k, (p j).toReal * z ^ j) +
        ∑' t : ℕ, (p (t + k)).toReal * z ^ (t + k) =
          ∑' t : ℕ, (p t).toReal * z ^ t := by
    simpa using Summable.sum_add_tsum_nat_add k (summable_pgf p hz0 hz1)
  calc
    (∑' t : ℕ, (p t).toReal * z ^ t) =
        (∑ j ∈ Finset.range k, (p j).toReal * z ^ j) +
          ∑' t : ℕ, (p (t + k)).toReal * z ^ (t + k) := by
          simpa using hsplit.symm
    _ = (∑ j ∈ Finset.range k, (p j).toReal * z ^ j) +
          z ^ k * (∑' t : ℕ, (p (t + k)).toReal * z ^ t) := by
          congr 1
          calc
            (∑' t : ℕ, (p (t + k)).toReal * z ^ (t + k)) =
                ∑' t : ℕ, z ^ k * ((p (t + k)).toReal * z ^ t) := by
                  refine tsum_congr ?_
                  intro t
                  calc
                    (p (t + k)).toReal * z ^ (t + k) =
                        (p (t + k)).toReal * (z ^ t * z ^ k) := by
                          rw [pow_add]
                    _ = z ^ k * ((p (t + k)).toReal * z ^ t) := by ring
            _ = z ^ k * (∑' t : ℕ, (p (t + k)).toReal * z ^ t) := by
                  rw [tsum_mul_left]

/-- One coefficient can be split off from the shifted residual series. -/
private theorem shifted_residual_split (p : PMF ℕ) (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' t : ℕ, (p (t + k)).toReal * z ^ t) =
      (p k).toReal + z * (∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ t) := by
  -- Split off the zeroth term and factor one power of `z` from the remaining tail.
  have hsplit :
      (∑ j ∈ Finset.range 1, (p (j + k)).toReal * z ^ j) +
        ∑' t : ℕ, (p ((t + 1) + k)).toReal * z ^ (t + 1) =
          ∑' t : ℕ, (p (t + k)).toReal * z ^ t := by
    simpa [Nat.add_assoc] using
      Summable.sum_add_tsum_nat_add 1 (shifted_residual_summable p k hz0 hz1)
  calc
    (∑' t : ℕ, (p (t + k)).toReal * z ^ t) =
        (∑ j ∈ Finset.range 1, (p (j + k)).toReal * z ^ j) +
          ∑' t : ℕ, (p ((t + 1) + k)).toReal * z ^ (t + 1) := by
          simpa using hsplit.symm
    _ = (p k).toReal + ∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ (t + 1) := by
          simp [Nat.add_left_comm, Nat.add_comm]
    _ = (p k).toReal + z * (∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ t) := by
          congr 1
          calc
            (∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ (t + 1)) =
                ∑' t : ℕ, z * ((p (t + (k + 1))).toReal * z ^ t) := by
                  refine tsum_congr ?_
                  intro t
                  calc
                    (p (t + (k + 1))).toReal * z ^ (t + 1) =
                        (p (t + (k + 1))).toReal * (z ^ t * z) := by
                          rw [pow_succ]
                    _ = z * ((p (t + (k + 1))).toReal * z ^ t) := by ring
            _ = z * (∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ t) := by
                  rw [tsum_mul_left]

/-- The shifted residual differs from its leading coefficient by at most the
evaluation point `z`. -/
private theorem shifted_residual_singleton_error_le (p : PMF ℕ) (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    |((∑' t : ℕ, (p (t + k)).toReal * z ^ t) - (p k).toReal)| ≤ z := by
  -- Rewrite the error as `z` times a nonnegative shifted tail and bound that tail by total mass `1`.
  let tail : ℝ := ∑' t : ℕ, (p (t + (k + 1))).toReal * z ^ t
  have htail_nonneg : 0 ≤ tail := by
    -- Every term in the shifted tail is nonnegative.
    dsimp [tail]
    refine tsum_nonneg ?_
    intro t
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hz0 _)
  have htail_le_shifted_mass :
      tail ≤ ∑' t : ℕ, (p (t + (k + 1))).toReal := by
    -- Dropping the factor `z ^ t ≤ 1` can only increase the nonnegative series.
    dsimp [tail]
    refine Summable.tsum_le_tsum ?_ (shifted_residual_summable p (k + 1) hz0 hz1)
      (shifted_mass_summable p (k + 1))
    intro t
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz0 hz1.le)
  have hshifted_mass_le_one :
      (∑' t : ℕ, (p (t + (k + 1))).toReal) ≤ 1 := by
    -- The shifted mass series is a tail of the full mass series, whose total sum is `1`.
    have hsplit_mass :
        (∑ j ∈ Finset.range (k + 1), (p j).toReal) + ∑' t : ℕ, (p (t + (k + 1))).toReal =
          1 := by
      simpa [tsum_toReal_eq_one] using
        Summable.sum_add_tsum_nat_add (k + 1) (ENNReal.summable_toReal p.tsum_coe_ne_top)
    have hprefix_nonneg :
        0 ≤ ∑ j ∈ Finset.range (k + 1), (p j).toReal := by
      exact Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
    linarith
  have htail_le_one : tail ≤ 1 := le_trans htail_le_shifted_mass hshifted_mass_le_one
  have hdiff :
      ((∑' t : ℕ, (p (t + k)).toReal * z ^ t) - (p k).toReal) = z * tail := by
    -- The split formula isolates the leading coefficient exactly.
    have hsplit := shifted_residual_split p k hz0 hz1
    dsimp [tail]
    linarith
  rw [hdiff, abs_of_nonneg (mul_nonneg hz0 htail_nonneg)]
  nlinarith

/-- Convergence of singleton masses implies convergence of the probability
generating functions on the whole unit interval. -/
theorem pgfConvergesOnUnitInterval_of_massConvergesTo (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    MassConvergesTo μn μ →
      PGFConvergesOnUnitInterval μn μ := by
  intro hmass z
  rcases z with ⟨z, hz0, hz1⟩
  by_cases hzEq : z = 1
  · -- At `z = 1`, every pgf equals the total mass `1`.
    subst hzEq
    have hconst :
        (fun n : ℕ ↦ probabilityGeneratingFunctionReal (μn n) (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      funext n
      simp [probabilityGeneratingFunctionReal_apply, tsum_toReal_eq_one]
    rw [hconst]
    simpa [probabilityGeneratingFunctionReal_apply, tsum_toReal_eq_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)))
  · have hzlt : z < 1 := lt_of_le_of_ne hz1 hzEq
    -- For `0 ≤ z < 1`, use dominated convergence with the geometric majorant `z^k`.
    simpa [probabilityGeneratingFunctionReal_apply] using
      (tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => z ^ k) (by
        exact summable_geometric_of_lt_one hz0 hzlt) (by
          intro k
          simpa [mul_comm] using (hmass k).const_mul (z ^ k)) (by
            filter_upwards with n k
            have hpk : ((μn n) k).toReal ≤ 1 := by
              have hpk' : ((μn n).toMeasure).real ({k} : Set ℕ) ≤ 1 :=
                MeasureTheory.measureReal_le_one (μ := (μn n).toMeasure) (s := ({k} : Set ℕ))
              simpa [MeasureTheory.Measure.real_def, PMF.toMeasure_apply_singleton,
                measurableSet_singleton] using hpk'
            have hzpow_nonneg : 0 ≤ z ^ k := pow_nonneg hz0 _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hzpow_nonneg)]
            nlinarith))

/-- Pointwise convergence of probability generating functions on an initial interval
`[0,η)` with `0 < η < 1` implies convergence of the singleton masses by coefficient extraction. -/
theorem massConvergesTo_of_pgfConvergesOnInitialInterval (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    PGFConvergesOnInitialInterval μn μ →
      MassConvergesTo μn μ := by
  intro hpgf
  rcases (pgfConvergesOnInitialInterval_iff μn μ).mp hpgf with
    ⟨η, hη, hseries⟩
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  rw [Metric.tendsto_atTop]
  intro ε hε
  let z : ℝ := min (η / 2) (ε / 5)
  have hz_pos : 0 < z := by
    -- Choose a strictly positive evaluation point that is small enough for the final error bound.
    dsimp [z]
    refine lt_min ?_ ?_
    · have hηpos : 0 < η := hη.1
      linarith
    · linarith
  have hz0 : 0 ≤ z := le_of_lt hz_pos
  have hz_eta : z < η := by
    -- The point `z` lies in the initial interval of pgf convergence.
    have hz_le : z ≤ η / 2 := by
      dsimp [z]
      exact min_le_left _ _
    have hhalf_lt : η / 2 < η := by
      linarith
    exact lt_of_le_of_lt hz_le hhalf_lt
  have hz1 : z < 1 := lt_trans hz_eta hη.2
  have hz_small : z ≤ ε / 5 := by
    dsimp [z]
    exact min_le_right _ _
  have hz_mem : z ∈ Set.Ico (0 : ℝ) η := ⟨hz0, hz_eta⟩
  let residual : PMF ℕ → ℕ → ℝ := fun p m ↦ ∑' t : ℕ, (p (t + m)).toReal * z ^ t
  have hfull :
      Tendsto (fun n ↦ ∑' t : ℕ, ((μn n) t).toReal * z ^ t) atTop
        (𝓝 (∑' t : ℕ, (μ t).toReal * z ^ t)) :=
    hseries z hz_mem
  have hprefix :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range k, ((μn n) j).toReal * z ^ j) atTop
        (𝓝 (∑ j ∈ Finset.range k, (μ j).toReal * z ^ j)) := by
    -- The finite prefix converges because each earlier coefficient already converges.
    refine tendsto_finsetSum (Finset.range k) ?_
    intro j hj
    simpa using (ih j (Finset.mem_range.mp hj)).mul_const (z ^ j)
  have hscaled_eq_seq :
      (fun n ↦ z ^ k * residual (μn n) k) =
        (fun n ↦ (∑' t : ℕ, ((μn n) t).toReal * z ^ t) -
          ∑ j ∈ Finset.range k, ((μn n) j).toReal * z ^ j) := by
    -- `pgf_series_split_at` expresses the scaled residual as the pgf minus its finite prefix.
    funext n
    have hsplit := pgf_series_split_at (μn n) k hz0 hz1
    dsimp [residual]
    linarith
  have hscaled_eq_lim :
      z ^ k * residual μ k =
        (∑' t : ℕ, (μ t).toReal * z ^ t) - ∑ j ∈ Finset.range k, (μ j).toReal * z ^ j := by
    -- The same decomposition holds for the limiting law.
    have hsplit := pgf_series_split_at μ k hz0 hz1
    dsimp [residual]
    linarith
  have hscaled :
      Tendsto (fun n ↦ z ^ k * residual (μn n) k) atTop (𝓝 (z ^ k * residual μ k)) := by
    -- Subtracting the convergent prefix from the convergent pgf leaves the scaled residual.
    rw [hscaled_eq_seq]
    simpa [hscaled_eq_lim] using hfull.sub hprefix
  have hz_ne : z ≠ 0 := ne_of_gt hz_pos
  have hzpow_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
  have hresidual :
      Tendsto (fun n ↦ residual (μn n) k) atTop (𝓝 (residual μ k)) := by
    -- Cancel the nonzero factor `z ^ k` to recover convergence of the residual series itself.
    simpa [residual, hzpow_ne, mul_assoc] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (z ^ k)⁻¹) atTop (𝓝 ((z ^ k)⁻¹))).mul hscaled
  rw [Metric.tendsto_atTop] at hresidual
  rcases hresidual (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hresidual_lt : |residual (μn n) k - residual μ k| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have hleft_error :
      |((μn n) k).toReal - residual (μn n) k| ≤ z := by
    -- Each coefficient is within `z` of its shifted residual evaluation.
    dsimp [residual]
    simpa [abs_sub_comm] using shifted_residual_singleton_error_le (μn n) k hz0 hz1
  have hright_error :
      |residual μ k - (μ k).toReal| ≤ z := by
    -- The same coefficient-residual estimate holds for the limit law.
    dsimp [residual]
    simpa using shifted_residual_singleton_error_le μ k hz0 hz1
  have hstep1 :
      |((μn n) k).toReal - (μ k).toReal| ≤
        |((μn n) k).toReal - residual (μn n) k| +
          |residual (μn n) k - (μ k).toReal| := by
    exact abs_sub_le ((μn n) k).toReal (residual (μn n) k) (μ k).toReal
  have hstep2 :
      |residual (μn n) k - (μ k).toReal| ≤
        |residual (μn n) k - residual μ k| + |residual μ k - (μ k).toReal| := by
    exact abs_sub_le (residual (μn n) k) (residual μ k) (μ k).toReal
  have hmain_lt : |((μn n) k).toReal - (μ k).toReal| < ε := by
    linarith
  simpa [Real.dist_eq] using hmain_lt

/-- For probability laws on `ℕ`, convergence of singleton masses, convergence on all
subsets, convergence of the probability generating functions on `[0,1]`, and convergence on some
interval `[0,η)` with `η ∈ (0,1)` are equivalent. -/
theorem nat_convergence_tfae (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    List.TFAE
      [MassConvergesTo μn μ,
        SetwiseConvergesTo μn μ,
        PGFConvergesOnUnitInterval μn μ,
        PGFConvergesOnInitialInterval μn μ] := by
  tfae_have 1 → 2 := by
    -- First use the discrete tail argument to pass from singleton masses to arbitrary sets.
    exact setwiseConvergesTo_of_massConvergesTo μn μ
  tfae_have 2 → 1 := by
    -- Testing setwise convergence on singleton sets recovers the defining weak convergence.
    intro hset k
    simpa [SetwiseConvergesTo, MassConvergesTo,
      PMF.toMeasure_apply_singleton, measurableSet_singleton] using hset {k}
  tfae_have 3 → 4 := by
    -- Restricting convergence from `[0,1]` to `[0, 1 / 2)` is immediate.
    intro hpgf
    refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    intro z hz
    exact hpgf ⟨z, hz.1, hz.2.le.trans (by norm_num)⟩
  tfae_have 1 → 3 := by
    -- The forward pgf implication now follows from the dominated-convergence helper.
    exact pgfConvergesOnUnitInterval_of_massConvergesTo μn μ
  tfae_have 4 → 1 := by
    -- The only remaining step is the coefficient-extraction argument on a small interval.
    exact massConvergesTo_of_pgfConvergesOnInitialInterval μn μ
  tfae_finish

end PMF
