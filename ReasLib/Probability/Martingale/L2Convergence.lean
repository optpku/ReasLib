/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.LimitProcess
public import ReasLib.MeasureTheory.Function.LpConvergence
public import ReasLib.Probability.Martingale.SquareVariation
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import ReasLib.MeasureTheory.Function.L2
import ReasLib.Probability.Martingale.Convergence

/-!
# Second moments and martingale convergence in L²

For a square-integrable real discrete-time martingale, the second moment increases by
the expected squared increment at each step. Uniform boundedness of the second moments
is equivalent to convergence of the expected predictable square variation to a finite
limit. These conditions are also equivalent to `L²` convergence to the canonical
martingale limit, and imply almost-sure convergence to the same limit.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

open Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- The second moments of a square-integrable discrete-time martingale on a probability
space form a monotone sequence. -/
private lemma monotone_secondMoment [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    Monotone (fun n ↦ μ[fun ω ↦ X n ω ^ 2]) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  rw [← hX.integral_sq_increment_eq_sub_secondMoment hXsq n]
  exact integral_nonneg fun ω ↦ sq_nonneg (X (n + 1) ω - X n ω)

/-- The squared norm of the canonical `L²` class of a real function equals its second moment. -/
private lemma toLp_norm_sq_eq_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = μ[fun ω ↦ f ω ^ 2] := by
  calc
    ‖hf.toLp f‖ ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = μ[fun ω ↦ f ω * f ω] := inner_toLp_eq_integral_mul hf hf
    _ = μ[fun ω ↦ f ω ^ 2] := by simp only [pow_two]

/-- A uniform bound on the second moments of square-integrable real functions gives a
uniform bound on their extended `L²` seminorms. -/
private lemma eLpNorm_two_bounded_of_secondMoment_bounded
    (hX2 : ∀ n, MemLp (X n) 2 μ)
    (hbounded : ∃ C : ℝ, ∀ n, μ[fun ω ↦ X n ω ^ 2] ≤ C) :
    ∃ R : NNReal, ∀ n, eLpNorm (X n) 2 μ ≤ R := by
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨(Real.sqrt (max C 0)).toNNReal, fun n ↦ ?_⟩
  simpa only [ENNReal.ofReal] using
    (eLpNorm_two_le_of_integral_sq_le μ (hX2 n) ((hC n).trans (le_max_left C 0)))

/-- The second moments of a real sequence converging in `L²` are uniformly bounded. -/
private lemma secondMoment_bounded_of_tendstoInLp_two
    {L : Ω → ℝ} (hLp : TendstoInLp 2 μ X L) :
    ∃ C : ℝ, ∀ n, μ[fun ω ↦ X n ω ^ 2] ≤ C := by
  have hNormTendsto := hLp.tendsto_toLp.norm
  obtain ⟨R, hR⟩ := hNormTendsto.bddAbove_range
  have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans (hR (Set.mem_range_self 0))
  refine ⟨R ^ 2, fun n ↦ ?_⟩
  have hnorm_le : ‖(hLp.memLpSeq n).toLp (X n)‖ ≤ R := hR (Set.mem_range_self n)
  calc
    μ[fun ω ↦ X n ω ^ 2] = ‖(hLp.memLpSeq n).toLp (X n)‖ ^ 2 :=
      (toLp_norm_sq_eq_integral_sq (hLp.memLpSeq n)).symm
    _ ≤ R ^ 2 := by
      simpa only [pow_two] using
        mul_le_mul hnorm_le hnorm_le (norm_nonneg _) hR_nonneg

/-- For a square-integrable real discrete-time martingale on a probability space, the following
are equivalent: its second moments are uniformly bounded above, its expected square variation
converges to a finite limit, it converges in `L²` to its canonical limit process, and it
converges both almost surely and in `L²` to that same limit process. -/
public theorem Martingale.secondMoment_tfae [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hX2 : ∀ n, MemLp (X n) 2 μ) :
    List.TFAE [
      ∃ C : ℝ, ∀ n, μ[fun ω ↦ X n ω ^ 2] ≤ C,
      ∃ a : ℝ, Tendsto (fun n ↦ μ[squareVariation X ℱ μ n]) atTop (𝓝 a),
      TendstoInLp 2 μ X (ℱ.limitProcess X μ),
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
        TendstoInLp 2 μ X (ℱ.limitProcess X μ)
    ] := by
  have hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ := fun n ↦
    (memLp_two_iff_integrable_sq (hX2 n).aestronglyMeasurable).1 (hX2 n)
  let secondMoment : ℕ → ℝ := fun n ↦ μ[fun ω ↦ X n ω ^ 2]
  have hVariation (n : ℕ) :
      μ[squareVariation X ℱ μ n] = secondMoment n - secondMoment 0 :=
    integral_squareVariation_eq_sub_secondMoment hX hXsq n
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨C, hC⟩
      have hBdd : BddAbove (Set.range secondMoment) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact hC n
      have hSecondMomentTendsto : Tendsto secondMoment atTop (𝓝 (iSup secondMoment)) :=
        tendsto_atTop_ciSup (monotone_secondMoment hX hXsq) hBdd
      refine ⟨iSup secondMoment - secondMoment 0, ?_⟩
      simpa only [hVariation] using
        hSecondMomentTendsto.sub
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ ↦ secondMoment 0) atTop (𝓝 (secondMoment 0)))
    · rintro ⟨a, ha⟩
      have hSecondMomentTendsto : Tendsto secondMoment atTop (𝓝 (a + secondMoment 0)) := by
        simpa only [hVariation, sub_add_cancel] using
          ha.add
            (tendsto_const_nhds :
              Tendsto (fun _ : ℕ ↦ secondMoment 0) atTop (𝓝 (secondMoment 0)))
      obtain ⟨C, hC⟩ := hSecondMomentTendsto.bddAbove_range
      exact ⟨C, fun n ↦ hC (Set.mem_range_self n)⟩
  tfae_have 1 → 4 := by
    intro hBound
    have hLpBound : ∃ R : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal (2 : ℝ)) μ ≤ R := by
      simpa only [ENNReal.ofReal_ofNat] using
        eLpNorm_two_bounded_of_secondMoment_bounded hX2 hBound
    obtain ⟨_, _, hAe, hLp⟩ :=
      martingale_convergence_to_memLp_limitProcess_of_lp_bounded hX one_lt_two hLpBound
    exact ⟨hAe, by simpa only [ENNReal.ofReal_ofNat] using hLp⟩
  tfae_have 4 → 3 := by
    intro h
    exact h.2
  tfae_have 3 → 1 := by
    intro hLp
    exact secondMoment_bounded_of_tendstoInLp_two hLp
  tfae_finish

end MeasureTheory
