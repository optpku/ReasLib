/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Asymptotics
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Asymptotics
public import ReasLib.Analysis.SpecialFunctions.Logarithm
public import ReasLib.Analysis.Asymptotics.Ratio
public import ReasLib.Analysis.Asymptotics.PowerLog
public import ReasLib.Analysis.InverseProblems.Tikhonov.Balance

/-!
# Rate calculus for Tikhonov risk

The checks specialize the quotient, power, logarithmic-profile, and scalar balance
results to sequences.
-/

open Filter Asymptotics
open scoped Topology

#check (_root_.Asymptotics.isEquivalent_const_mul_of_div_tendsto :
  ∀ {f g : ℕ → ℝ} {C : ℝ}
      (hC : C ≠ 0) (h : Tendsto (fun n ↦ f n / g n) atTop (𝓝 C)),
      f ~[atTop] (fun n ↦ C * g n))

#check (_root_.Asymptotics.IsEquivalent.of_rpow_const_mul :
  ∀ {α δ : ℕ → ℝ} {a C : ℝ}
      (ha : a ≠ 0) (hC : 0 < C) (hδ : ∀ n, 0 ≤ δ n)
      (hα : ∀ᶠ n in atTop, 0 < α n)
      (h : (fun n ↦ (α n) ^ a) ~[atTop] (fun n ↦ C * δ n)),
      α ~[atTop] (fun n ↦ C ^ (1 / a) * (δ n) ^ (1 / a)))

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.RateCalculus -/
#check (_root_.TikhonovEstimation.rate_of_balance :
  ∀ {α δ B V : ℕ → ℝ} {u v C D : ℝ}
      (ha : 1 + v - u ≠ 0) (hC : 0 < C) (hD : 0 < D)
      (hδ : ∀ n, 0 ≤ δ n) (hδpos : ∀ᶠ n in atTop, 0 < δ n)
      (hα : ∀ᶠ n in atTop, 0 < α n)
      (hB : Tendsto (fun n ↦ (α n) ^ u * B n) atTop (𝓝 D))
      (hV : Tendsto (fun n ↦ (α n) ^ v * V n) atTop (𝓝 C))
      (hbalance : ∀ᶠ n in atTop, α n * B n = δ n * V n),
      α ~[atTop] (fun n ↦ (C / D) ^ (1 / (1 + v - u)) *
      (δ n) ^ (1 / (1 + v - u))))

#check (_root_.Real.logPower_apply :
  ∀ a x : ℝ, Real.logPower a x = x ^ a * (-Real.log x))

#check (_root_.Real.logPower_tendsto_zero :
  ∀ {α : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
      (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
      Tendsto (fun n ↦ Real.logPower a (α n)) atTop (𝓝 0))

#check (_root_.Real.log_inv_logPower_equivalent :
  ∀ {α : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
      (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
      (fun n ↦ Real.log ((Real.logPower a (α n))⁻¹)) ~[atTop]
      (fun n ↦ a * (-Real.log (α n))))

#check (_root_.Asymptotics.IsEquivalent.of_logPower :
  ∀ {α β : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
      (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n)
      (hβ : Tendsto β atTop (𝓝 0)) (hβpos : ∀ᶠ n in atTop, 0 < β n)
      (heq : (fun n ↦ Real.logPower a (α n)) ~[atTop] (fun n ↦ Real.logPower a (β n))),
      α ~[atTop] β)

#check (_root_.TikhonovEstimation.critical_rate_of_balance :
  ∀ {α β δ B V : ℕ → ℝ} {v C D : ℝ}
      (ha : 0 < 1 + v) (hC : 0 < C) (hD : 0 < D)
      (hδpos : ∀ᶠ n in atTop, 0 < δ n)
      (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n)
      (hβ : Tendsto β atTop (𝓝 0)) (hβpos : ∀ᶠ n in atTop, 0 < β n)
      (hB : Tendsto (fun n ↦ B n / (-Real.log (α n))) atTop (𝓝 D))
      (hV : Tendsto (fun n ↦ (α n) ^ v * V n) atTop (𝓝 C))
      (hbalance : ∀ᶠ n in atTop, α n * B n = δ n * V n)
      (hroot : ∀ᶠ n in atTop, Real.logPower (1 + v) (β n) = (C / D) * δ n),
      α ~[atTop] β)

#check (_root_.TikhonovEstimation.risk_normalized_tendsto :
  ∀ {α δ B₂ B₃ V₂ V₃ : ℕ → ℝ} {r C₂ C₃ T : ℝ}
      (hα : ∀ᶠ n in atTop, 0 < α n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
      (hB₃ : ∀ᶠ n in atTop, B₃ n ≠ 0)
      (hbalance : ∀ᶠ n in atTop, α n * B₃ n = δ n * V₃ n)
      (hB : Tendsto (fun n ↦ B₂ n / B₃ n) atTop (𝓝 T))
      (hV₂ : Tendsto (fun n ↦ (α n) ^ r * V₂ n) atTop (𝓝 C₂))
      (hV₃ : Tendsto (fun n ↦ (α n) ^ (r + 1) * V₃ n) atTop (𝓝 C₃)),
      Tendsto (fun n ↦ ((α n) ^ 2 * B₂ n + δ n * V₂ n) /
      (δ n * (α n) ^ (-r))) atTop (𝓝 (C₂ + C₃ * T)))

#check (_root_.TikhonovEstimation.bias_ratio_of_scaled_limits :
  ∀ {α B₂ B₃ : ℕ → ℝ} {u D₂ D₃ : ℝ}
      (hα : ∀ᶠ n in atTop, 0 < α n) (hD₃ : D₃ ≠ 0)
      (h₂ : Tendsto (fun n ↦ (α n) ^ u * B₂ n) atTop (𝓝 D₂))
      (h₃ : Tendsto (fun n ↦ (α n) ^ u * B₃ n) atTop (𝓝 D₃)),
      Tendsto (fun n ↦ B₂ n / B₃ n) atTop (𝓝 (D₂ / D₃)))

public section

namespace TikhonovEstimation.PowerRisk

/-- A nonzero quotient limit gives asymptotic equivalence to the denominator
multiplied by that limit. -/
lemma equivalent_const_mul_of_div_tendsto {f g : ℕ → ℝ} {C : ℝ}
    (hC : C ≠ 0) (h : Tendsto (fun n ↦ f n / g n) atTop (𝓝 C)) :
    f ~[atTop] (fun n ↦ C * g n) :=
  _root_.Asymptotics.isEquivalent_const_mul_of_div_tendsto hC h

export Real (logPower)

end TikhonovEstimation.PowerRisk
