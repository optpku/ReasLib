/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Support
public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Symmetric truncations of Lebesgue measure

The restrictions of Lebesgue measure to `[-n, n]` converge vaguely to
Lebesgue measure on the real line. Each compactly supported continuous
test function has its full Lebesgue integral once the interval contains
its support. The truncations have no weak limit among finite measures
because their total masses are `2n` and diverge.
-/

@[expose] public section

open Filter
open scoped CompactlySupported Topology

namespace MeasureTheory

/-- The `n`-th truncated Lebesgue measure on `ℝ` is the restriction of volume to `[-n, n]`. -/
noncomputable def volumeRestrictSymmIcc (n : ℕ) : Measure ℝ :=
  volume.restrict (Set.Icc (-(n : ℝ)) n)

/-- Lebesgue volume on `[-n, n]` as a bundled finite measure in the weak topology. -/
noncomputable def finiteVolumeRestrictSymmIcc (n : ℕ) : FiniteMeasure ℝ :=
  ⟨volumeRestrictSymmIcc n, Real.isFiniteMeasure_restrict_Icc (-(n : ℝ)) n⟩

/-- The underlying measure of the bundled truncation is Lebesgue volume restricted to `[-n, n]`. -/
theorem coe_finiteVolumeRestrictSymmIcc (n : ℕ) :
    (finiteVolumeRestrictSymmIcc n : Measure ℝ) = volumeRestrictSymmIcc n :=
  rfl

/-- Restricting Lebesgue measure to `[-n, n]` preserves the integral of a compactly supported
continuous function whose topological support is contained in that interval. -/
theorem integral_volumeRestrictSymmIcc_eq_of_tsupport_subset
    (f : C_c(ℝ, ℝ)) (n : ℕ) (hsub : tsupport f ⊆ Set.Icc (-(n : ℝ)) n) :
    ∫ x, f x ∂volumeRestrictSymmIcc n = ∫ x, f x ∂volume := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  exact Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hsub hx'))

/-- Above some natural threshold, every symmetric truncation contains the topological support
of a given compactly supported continuous test function, so its integral is the Lebesgue integral. -/
theorem integral_volumeRestrictSymmIcc_eventually_eq (f : C_c(ℝ, ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, ∫ x, f x ∂volumeRestrictSymmIcc n = ∫ x, f x ∂volume := by
  obtain ⟨R, _, hRsub⟩ := f.exists_tsupport_subset_Icc
  refine ⟨Nat.ceil R, ?_⟩
  intro n hn
  apply integral_volumeRestrictSymmIcc_eq_of_tsupport_subset
  have hceiln : (Nat.ceil R : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hRn : R ≤ (n : ℝ) := (Nat.le_ceil R).trans hceiln
  exact hRsub.trans (Set.Icc_subset_Icc (neg_le_neg hRn) hRn)

/-- The total mass of Lebesgue volume restricted to `[-n, n]` is `2n`. -/
theorem mass_finiteVolumeRestrictSymmIcc (n : ℕ) :
    ((finiteVolumeRestrictSymmIcc n).mass : ℝ) = (2 : ℝ) * n := by
  have hIcc : (-(n : ℝ)) ≤ n := neg_le_self (Nat.cast_nonneg n)
  calc
    ((finiteVolumeRestrictSymmIcc n).mass : ℝ) = (volumeRestrictSymmIcc n).real Set.univ := by
      simpa only [ENNReal.coe_toReal, measureReal_def, coe_finiteVolumeRestrictSymmIcc] using
        congrArg ENNReal.toReal (FiniteMeasure.ennreal_mass (μ := finiteVolumeRestrictSymmIcc n))
    _ = volume.real (Set.Icc (-(n : ℝ)) n) := measureReal_restrict_apply_univ _
    _ = (2 : ℝ) * n := by rw [Real.volume_real_Icc_of_le hIcc, sub_neg_eq_add, two_mul]

/-- Lebesgue volume restricted to `[-n, n]` converges vaguely to Lebesgue volume on `ℝ`.
Each compactly supported test function has the same integral once the interval contains its
topological support. -/
theorem volumeRestrictSymmIcc_vaguelyConverges :
    radonMeasureVaguelyConvergesTo volumeRestrictSymmIcc volume := by
  refine radonMeasureVaguelyConvergesTo_of_eventuallyEq_integral
    volumeRestrictSymmIcc volume (IsRadonMeasure.of_owner volume) ?_ ?_
  · intro n
    rw [← coe_finiteVolumeRestrictSymmIcc]
    exact (finiteVolumeRestrictSymmIcc n).isRadonMeasure_of_polish
  · intro f
    exact eventually_atTop.2 (integral_volumeRestrictSymmIcc_eventually_eq f)

/-- The finite Lebesgue measures on `[-n, n]` have no weak limit among finite measures on `ℝ`,
since their total masses diverge. -/
theorem finiteVolumeRestrictSymmIcc_not_weaklyConvergent :
    ¬ ∃ μ : FiniteMeasure ℝ,
      Tendsto finiteVolumeRestrictSymmIcc atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  have hMass : Tendsto (fun n : ℕ ↦ (2 : ℝ) * n) atTop (𝓝 (μ.mass : ℝ)) := by
    simpa only [Function.comp_def, mass_finiteVolumeRestrictSymmIcc] using
      (NNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
  exact not_tendsto_atTop_of_tendsto_nhds hMass
    (Tendsto.const_mul_atTop' zero_lt_two tendsto_natCast_atTop_atTop)

end MeasureTheory
