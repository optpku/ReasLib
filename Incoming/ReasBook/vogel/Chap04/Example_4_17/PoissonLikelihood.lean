/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.PoissonLikelihood
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Likelihood for a finite Poisson vector

The positive orthant of the real coordinate space consists of the vectors with every coordinate
strictly positive. The Poisson negative log-likelihood has a variable part and an additive
log-factorial constant, and the likelihood itself is a finite product of singleton masses.
-/

open scoped BigOperators NNReal

universe u

/- The positive orthant is the product of the open positive rays in the coordinate space. -/
#check (_root_.PoissonLikelihood.positiveOrthant.{u} : (ι : Type u) → Set (ι → ℝ))

/- Membership in the positive orthant means that every coordinate is strictly positive. -/
#check (@_root_.PoissonLikelihood.mem_positiveOrthant_iff.{u} :
  ∀ {ι : Type u} (lambda : ι → ℝ),
    lambda ∈ PoissonLikelihood.positiveOrthant ι ↔ ∀ i, 0 < lambda i)

/- The additive constant `∑ i, log ((d i)!)` in the Poisson negative log-likelihood. -/
#check (@_root_.PoissonLikelihood.poissonNegLogLikelihoodConst.{u} :
  ∀ {ι : Type u} [Fintype ι], (ι → ℕ) → ℝ)

/- The defining finite-sum formula for `poissonNegLogLikelihoodConst`. -/
#check (@_root_.PoissonLikelihood.poissonNegLogLikelihoodConst_def.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ),
    PoissonLikelihood.poissonNegLogLikelihoodConst d = ∑ i, Real.log ((Nat.factorial (d i)) : ℝ))

/- The variable part `∑ i, (λ i - d i * log (λ i))` of the Poisson negative log-likelihood. -/
#check (@_root_.PoissonLikelihood.poissonNegLogLikelihood.{u} :
  ∀ {ι : Type u} [Fintype ι], (ι → ℕ) → (ι → ℝ) → ℝ)

/- The defining finite-sum formula for `poissonNegLogLikelihood`. -/
#check (@_root_.PoissonLikelihood.poissonNegLogLikelihood_def.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ) (lambda : ι → ℝ),
    PoissonLikelihood.poissonNegLogLikelihood d lambda =
      ∑ i, (lambda i - (d i : ℝ) * Real.log (lambda i)))

/- vogel | Chap04.Example_4_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_17.PoissonLikelihood
The likelihood of the count vector is the product of the coordinate Poisson masses,
obtained by evaluating the product measure on the observed singleton.
-/
#check (@_root_.PoissonLikelihood.likelihood_poissonVector_eq.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ) (rate : ι → ℝ≥0),
    ProbabilityTheory.likelihood
        (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
        (fun i ↦ (d i : ℝ))
        rate =
      ∏ i, Real.exp (-(rate i : ℝ)) * (rate i : ℝ) ^ d i / ((Nat.factorial (d i)) : ℝ))
