/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyAsymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Critical Tikhonov discrepancy in Remark 7.28

The critical spectral balance gives asymptotic equivalence with the small
logarithmic root benchmark and a normalized quotient tending to one.
The positive-index specification of the discrepancy equation is recorded
alongside the benchmark properties.
-/

public section

open scoped Topology

namespace TikhonovDiscrepancy

/- vogel | Chap07.Remark_7_28 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_28.CriticalDiscrepancy
In the critical regime, the scalar spectral balance implies asymptotic
equivalence of the parameter family and the canonical discrepancy benchmark. -/
#check (@_root_.TikhonovDiscrepancy.SequenceModel.critical :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    SequenceModel.HasBalance b c p q σ α →
    Asymptotics.IsEquivalent Filter.atTop α (betaDiscrep b c p σ))

-- At a positive index, the family specifies nonnegativity and equation (7.90).
#check (@_root_.TikhonovDiscrepancy.IsTikhonovDiscrepancyParameterFamily.spec :
  ∀ {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℕ → H →L[ℝ] F} {d : ℕ → F} {Rtikh : ℕ → ℝ → F →L[ℝ] H}
    {σ : ℝ} {α : ℕ → ℝ},
    IsTikhonovDiscrepancyParameterFamily K d Rtikh σ α →
    ∀ n : ℕ+, 0 ≤ α n ∧ IsTikhonovDiscrepancyParameter K d Rtikh σ n (α n))

-- Eventual positivity supplies the nonvanishing needed for the quotient criterion.
#check (_root_.TikhonovDiscrepancy.betaDiscrep_eventually_ne :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    ∀ᶠ n : ℕ in Filter.atTop, betaDiscrep b c p σ n ≠ 0)

-- Beyond a finite prefix the benchmark satisfies the profile equation on the small branch.
#check (_root_.TikhonovDiscrepancy.betaDiscrep_eventually_smallBranch_and_profile :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < betaDiscrep b c p σ n ∧
        betaDiscrep b c p σ n ≤ Real.exp (-(p / (2 * p + 1))) ∧
        criticalProfile p (betaDiscrep b c p σ n) =
          ((σ ^ 2) / (n : ℝ)) * b⁻¹ * c ^ ((p + 1) / p) * p *
            (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0))

section
variable (b c p σ : ℝ) (α : ℕ → ℝ)
variable (h_beta_ne : ∀ᶠ n : ℕ in Filter.atTop, betaDiscrep b c p σ n ≠ 0)

-- Under eventual benchmark nonvanishing, equivalence yields the pointwise quotient limit.
#check ((_root_.Asymptotics.isEquivalent_iff_tendsto_one
    (u := α) h_beta_ne).mp :
  Asymptotics.IsEquivalent Filter.atTop α (betaDiscrep b c p σ) →
    Filter.Tendsto (fun n ↦ α n / betaDiscrep b c p σ n) Filter.atTop (nhds 1))
end

-- The exact scalar balance gives the normalized critical quotient limit.
#check (@_root_.TikhonovDiscrepancy.SequenceModel.critical_div_tendsto_one :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    SequenceModel.HasBalance b c p q σ α →
    Filter.Tendsto (fun n ↦ α n / betaDiscrep b c p σ n) Filter.atTop (nhds 1))

/-- Under the scalar spectral balance, a critical discrepancy family is
asymptotically equivalent to the canonical critical benchmark. -/
theorem discrepancyFamily_isEquivalent_criticalBenchmark_local
    (b c p q σ : ℝ) (alphaDiscrep : ℕ → ℝ)
    (h_balance : SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    Asymptotics.IsEquivalent Filter.atTop alphaDiscrep (betaDiscrep b c p σ) :=
  SequenceModel.critical h_b h_c h_p h_q h_σ h_critical h_balance

end TikhonovDiscrepancy
