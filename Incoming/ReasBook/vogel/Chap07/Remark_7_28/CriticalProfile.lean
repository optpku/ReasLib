/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyBenchmark

/-!
# Critical Tikhonov discrepancy profile

Rescaling a positive input multiplies the profile by the corresponding power of the
scale and subtracts an exact logarithmic correction. For `p > 1`, the profile increases
strictly on the positive small branch through its cutoff, is positive at that cutoff,
and lies below the identity sufficiently close to zero from the right.

On the positive branch the profile is a positive multiple of `Real.negMulLog`
evaluated at the powered input, which sends the cutoff to `Real.exp (-1)`.
Dividing the profile by the input leaves a logarithmic-power factor that tends to zero.
-/

public section

open scoped Topology

noncomputable section

namespace TikhonovDiscrepancy

/- vogel | Chap07.Remark_7_28 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_28.CriticalProfile
The logarithmic profile in the critical benchmark root equation.
-/
#check (_root_.TikhonovDiscrepancy.criticalProfile : (p β : ℝ) → ℝ)

#check (_root_.TikhonovDiscrepancy.criticalProfile_def :
  ∀ (p β : ℝ), criticalProfile p β = -(β ^ ((2 * p + 1) / p) * Real.log β))

#check (@_root_.TikhonovDiscrepancy.criticalProfile_scale_exact :
  ∀ {p t β : ℝ}, 0 < t → 0 < β →
    criticalProfile p (t * β) =
      t ^ ((2 * p + 1) / p) * criticalProfile p β -
        t ^ ((2 * p + 1) / p) * β ^ ((2 * p + 1) / p) * Real.log t)

#check (@_root_.TikhonovDiscrepancy.criticalProfile_strictMonoOn_smallBranch :
  ∀ {p : ℝ}, 1 < p →
    StrictMonoOn (criticalProfile p) (Set.Ioc 0 (Real.exp (-(p / (2 * p + 1))))))

#check (@_root_.TikhonovDiscrepancy.criticalProfile_lt_self_eventually_small :
  ∀ {p : ℝ}, 1 < p →
    ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), criticalProfile p x < x)

#check (@_root_.TikhonovDiscrepancy.criticalProfileUpper_value_pos :
  ∀ {p : ℝ}, 1 < p → 0 < criticalProfile p (Real.exp (-(p / (2 * p + 1)))))

/-- The critical logarithmic profile as it appears in the benchmark root equation. -/
@[expose] def criticalProfileLocal (p β : ℝ) : ℝ :=
  criticalProfile p β

/-- The critical logarithmic profile is the negative product of the powered input
and its logarithm. -/
@[simp] theorem criticalProfileLocal_def (p β : ℝ) :
    criticalProfileLocal p β =
      -(β ^ ((2 * p + 1) / p) * Real.log β) :=
  criticalProfile_def p β

end TikhonovDiscrepancy
