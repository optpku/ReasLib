/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Likelihood

/-!
# Likelihood and maximum-likelihood estimation

Fixing the observed data gives a likelihood as a function of the model parameter.
Maximum-likelihood estimators maximize it over the feasible set, and strict positivity on
that set makes maximizing the log-likelihood equivalent.
-/

namespace ProbabilityTheory

universe u v

/- vogel | Chap04.Definition_4_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Definition_4_15.Likelihood -/
#check (@_root_.ProbabilityTheory.likelihood :
  ∀ {Θ : Type u} {Data : Type v} (model : Θ → Data → ℝ) (d : Data), Θ → ℝ)

#check (@_root_.ProbabilityTheory.likelihood_apply :
  ∀ {Θ : Type u} {Data : Type v} (model : Θ → Data → ℝ) (d : Data) (theta : Θ),
    likelihood model d theta = model theta d)

#check (@_root_.ProbabilityTheory.logLikelihood :
  ∀ {Θ : Type u} (L : Θ → ℝ), Θ → ℝ)

#check (@_root_.ProbabilityTheory.logLikelihood_apply :
  ∀ {Θ : Type u} (L : Θ → ℝ) (theta : Θ), logLikelihood L theta = Real.log (L theta))

#check (@_root_.ProbabilityTheory.IsMLEOn :
  ∀ {Θ : Type u} (L : Θ → ℝ) (s : Set Θ) (thetaHat : Θ), Prop)

#check (@_root_.ProbabilityTheory.isMLEOn_iff :
  ∀ {Θ : Type u} (L : Θ → ℝ) (s : Set Θ) (thetaHat : Θ),
    IsMLEOn L s thetaHat ↔ thetaHat ∈ s ∧ IsMaxOn L s thetaHat)

#check (@_root_.ProbabilityTheory.IsMLEOn.mem :
  ∀ {Θ : Type u} {L : Θ → ℝ} {s : Set Θ} {thetaHat : Θ}
    (h : IsMLEOn L s thetaHat), thetaHat ∈ s)

#check (@_root_.ProbabilityTheory.IsMLEOn.isMaxOn :
  ∀ {Θ : Type u} {L : Θ → ℝ} {s : Set Θ} {thetaHat : Θ}
    (h : IsMLEOn L s thetaHat), IsMaxOn L s thetaHat)

#check (@_root_.ProbabilityTheory.IsMLE :
  ∀ {Θ : Type u} (L : Θ → ℝ) (thetaHat : Θ), Prop)

#check (@_root_.ProbabilityTheory.isMLE_iff :
  ∀ {Θ : Type u} (L : Θ → ℝ) (thetaHat : Θ),
    IsMLE L thetaHat ↔ IsMaxOn L Set.univ thetaHat)

#check (@_root_.ProbabilityTheory.isMLEOn_iff_isMaxOn_logLikelihood :
  ∀ {Θ : Type u} (L : Θ → ℝ) (s : Set Θ) (thetaHat : Θ)
    (hpos : ∀ ⦃theta⦄, theta ∈ s → 0 < L theta),
    IsMLEOn L s thetaHat ↔ thetaHat ∈ s ∧ IsMaxOn (logLikelihood L) s thetaHat)

#check (@_root_.ProbabilityTheory.isMLE_iff_isMaxOn_logLikelihood :
  ∀ {Θ : Type u} (L : Θ → ℝ) (thetaHat : Θ) (hpos : ∀ theta, 0 < L theta),
    IsMLE L thetaHat ↔ IsMaxOn (logLikelihood L) Set.univ thetaHat)

end ProbabilityTheory
