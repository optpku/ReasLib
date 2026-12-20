/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Martingale.Convergence
public import ReasLib.Probability.Process.BinaryModel
import ReasLib.MeasureTheory.Function.UniformIntegrable

/-!
# Convergence of binary martingales

A real martingale for its natural filtration with binary finite truncations,
zero initial value, and bounded `L²` seminorms converges almost surely and
in `L²` to its canonical limit process. The limit belongs to `L²`, has mean
zero, and is strongly measurable for the supremum of the filtration.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 22.
-/

public section

open Filter MeasureTheory
open scoped NNReal ProbabilityTheory Topology

universe u

namespace ProbabilityTheory

/-- A real-valued martingale for its natural filtration with binary finite truncations, zero
initial value, and uniformly bounded `L²` seminorms converges almost surely and in `L²` to its
canonical limit. The limit is strongly measurable for the supremum of the filtration, belongs
to `L²`, and has mean zero. -/
theorem binaryMartingale_limitProcess_two
    {Ω : Type u} [MeasurableSpace Ω] (law : ProbabilityMeasure Ω) {X : ℕ → Ω → ℝ}
    (hX_binary : ∀ T, IsBinaryModel (fun i : Fin (T + 1) ↦ X i.1))
    (hX_mart : Martingale X (binaryNaturalFiltration X hX_binary) (law : Measure Ω))
    (hX0 : X 0 = 0)
    (hX_l2_bdd : ∃ C : NNReal, ∀ n, eLpNorm (X n) 2 (law : Measure Ω) ≤ C) :
    StronglyMeasurable[⨆ n, (binaryNaturalFiltration X hX_binary) n]
        (binaryLimitProcess (law : Measure Ω) X hX_binary) ∧
      MemLp (binaryLimitProcess (law : Measure Ω) X hX_binary) 2 (law : Measure Ω) ∧
      (∀ᵐ ω ∂(law : Measure Ω),
        Tendsto (fun n ↦ X n ω) atTop
          (𝓝 (binaryLimitProcess (law : Measure Ω) X hX_binary ω))) ∧
      TendstoInLp 2 (law : Measure Ω) X (binaryLimitProcess (law : Measure Ω) X hX_binary) ∧
      ((∫ ω, binaryLimitProcess (law : Measure Ω) X hX_binary ω ∂(law : Measure Ω)) = 0) := by
  have hbound : ∃ C : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal 2) (law : Measure Ω) ≤ C := by
    simpa only [ENNReal.ofReal_ofNat] using hX_l2_bdd
  obtain ⟨hMeas, hMem, hAE, hLp⟩ :=
    martingale_convergence_to_memLp_limitProcess_of_lp_bounded hX_mart
      (one_lt_two : (1 : ℝ) < 2) hbound
  have hMemX : ∀ n, MemLp (X n) (ENNReal.ofReal 2) (law : Measure Ω) := by
    obtain ⟨C, hC⟩ := hbound
    exact fun n ↦ (hC n).trans_lt ENNReal.coe_lt_top
  have hUI : UniformIntegrable X 1 (law : Measure Ω) :=
    uniformIntegrable_of_bounded_memLp_family_of_one_lt (law : Measure Ω)
      (one_lt_two : (1 : ℝ) < 2) hMemX hbound
  refine ⟨hMeas, ?_, hAE, ?_, ?_⟩
  · simpa only [binaryLimitProcess, ENNReal.ofReal_ofNat] using hMem
  · simpa only [binaryLimitProcess, tendstoInLp_iff_tendsto_eLpNorm, ENNReal.ofReal_ofNat]
      using hLp
  · simpa [binaryLimitProcess, hX0] using
      hX_mart.integral_limitProcess_eq_of_uniformIntegrable hUI 0

end ProbabilityTheory
