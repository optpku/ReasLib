/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import ReasLib.Probability.Distributions.Poisson
public import ReasLib.Probability.Distributions.Poisson.Convolution
public import ReasLib.Probability.Process.Basic
public import ReasLib.Probability.Process.Stationary

/-!
# Poisson counting processes

A Poisson process of rate `α` is a nondecreasing natural-valued process starting
at zero whose increments are independent and whose increment over `(s, t]` has
Poisson parameter `α * (t - s)`. The module derives the marginal laws and
stationarity of increments, and gives a criterion in terms of the Poisson
convolution semigroup.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A process on `[0,∞)` is Poisson with intensity `α` under `μ` if it is stochastic, starts at
`0`, is nondecreasing, has independent increments, and every increment over `(s,t]` has Poisson
law with parameter `α * (t - s)`. -/
class IsPoissonProcess (α : NNReal) (μ : Measure Ω) (N : NNReal → Ω → ℕ) : Prop where
  /-- A Poisson process is, in particular, a stochastic process. -/
  stochastic : IsStochasticProcess N
  /-- A Poisson process starts at `0`. -/
  zero : N 0 = 0
  /-- A Poisson process is a nondecreasing counting process. -/
  mono : Monotone N
  /-- Poisson processes have independent increments. -/
  indepIncrements : HasIndepIncrements N μ
  /-- Every increment over `(s,t]` has the expected Poisson law. -/
  poisson_increment :
    ∀ ⦃s t : NNReal⦄, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (α * (t - s))) μ

namespace IsPoissonProcess

/-- Any Poisson process is defined over a probability measure, since each positive-time increment
has Poisson law. -/
theorem isProbabilityMeasure
    {N : NNReal → Ω → ℕ} {μ : Measure Ω} {α : NNReal} (hN : IsPoissonProcess α μ N) :
    IsProbabilityMeasure μ := by
  let hLaw :
      HasLaw (fun ω ↦ N 1 ω - N 0 ω) (poissonMeasure (α * (1 - 0))) μ :=
    hN.poisson_increment (show (0 : NNReal) ≤ 1 from bot_le)
  exact hLaw.isProbabilityMeasure

/-- The textbook strict-increment formulation is an immediate corollary of the `s ≤ t` increment
law. -/
theorem poisson_increment_of_lt
    {N : NNReal → Ω → ℕ} {μ : Measure Ω} {α : NNReal}
    (hN : IsPoissonProcess α μ N) {s t : NNReal} (hst : s < t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (α * (t - s))) μ :=
  hN.poisson_increment (le_of_lt hst)

/-- The marginal law at time `t` is the Poisson law with parameter `α t`. -/
theorem poisson_law
    {N : NNReal → Ω → ℕ} {μ : Measure Ω} {α : NNReal}
    (hN : IsPoissonProcess α μ N) (t : NNReal) :
    HasLaw (N t) (poissonMeasure (α * t)) μ := by
  simpa [hN.zero] using
    (show HasLaw (fun ω ↦ N t ω - N 0 ω) (poissonMeasure (α * (t - 0))) μ from
      hN.poisson_increment (show (0 : NNReal) ≤ t from bot_le))

/-- A Poisson process with intensity `θ` has stationary independent increments. Its increments
over intervals of length `s` have the same Poisson law with parameter `θ * s`. -/
theorem hasStationaryIndependentIncrements
    {μ : Measure Ω} {θ : NNReal} {N : NNReal → Ω → ℕ}
    (hN : IsPoissonProcess θ μ N) : HasStationaryIndependentIncrements N μ := by
  refine ⟨hN.indepIncrements, ?_⟩
  intro r s t
  have hleft_order : t + r ≤ (s + t) + r := by
    rw [add_assoc]
    exact le_add_self
  have hright_order : r ≤ s + r := le_add_self
  have hleft_length : ((s + t) + r) - (t + r) = s := by
    rw [add_assoc, add_tsub_cancel_right]
  have hright_length : (s + r) - r = s := add_tsub_cancel_right s r
  have hleft := hN.poisson_increment hleft_order
  have hright := hN.poisson_increment hright_order
  rw [hleft_length] at hleft
  rw [hright_length] at hright
  exact hleft.identDistrib hright

end IsPoissonProcess

namespace ProbabilityTheory

/-- Independent increments of a counting process on nonnegative real times force the underlying
measure to be a probability measure. -/
lemma hasIndepIncrements_isProbabilityMeasure
    {N : NNReal → Ω → ℕ} {μ : Measure Ω} (hindep : HasIndepIncrements N μ) :
    IsProbabilityMeasure μ :=
  (hindep.nat (t := fun _ : ℕ ↦ (0 : NNReal)) monotone_const).isProbabilityMeasure

/-- The constant zero process has independent increments. -/
lemma hasIndepIncrements_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    HasIndepIncrements (fun _ _ ↦ (0 : ℕ) : NNReal → Ω → ℕ) μ := by
  refine HasIndepIncrements.of_nat (X := (fun _ _ ↦ (0 : ℕ) : NNReal → Ω → ℕ)) ?_
  intro _ _ _
  -- Proof comment: every increment is the constant zero random variable, so each measurable event
  -- is either `∅` or `univ`, and the independence identity is tautological.
  simpa using
    (show iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℕ)) μ from by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro s sets _
      classical
      by_cases hempty : ∃ i ∈ s, (0 : ℕ) ∉ sets i
      · rcases hempty with ⟨i, hi, hnot⟩
        have hpreimage_empty :
            (fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets i = ∅ := by
          ext ω
          simp [hnot]
        have hinter : (⋂ j ∈ s, (fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets j) = ∅ := by
          rw [Set.iInter₂_eq_empty_iff]
          intro ω
          refine ⟨i, hi, ?_⟩
          simp [hnot]
        have hprod_zero : ∏ j ∈ s, μ ((fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets j) = 0 := by
          exact Finset.prod_eq_zero hi (by simp [hpreimage_empty])
        rw [hinter, measure_empty]
        rw [hprod_zero]
      · have hmem : ∀ i ∈ s, (0 : ℕ) ∈ sets i := by
          intro i hi
          by_contra hnot
          exact hempty ⟨i, hi, hnot⟩
        have hpreimage_univ :
            ∀ i ∈ s, (fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets i = Set.univ := by
          intro i hi
          ext ω
          simp [hmem i hi]
        have hinter : (⋂ j ∈ s, (fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets j) = Set.univ := by
          refine Set.eq_univ_iff_forall.2 fun ω ↦ ?_
          exact Set.mem_iInter₂.2 fun i hi ↦ by simp [hmem i hi]
        have hprod_one : ∏ j ∈ s, μ ((fun _ : Ω ↦ (0 : ℕ)) ⁻¹' sets j) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          rw [hpreimage_univ i hi]
          exact measure_univ
        rw [hinter, hprod_one]
        simp)

end ProbabilityTheory

/-- A stochastic nondecreasing counting process starting at zero with independent increments
is a Poisson process of intensity `α` if every increment over `(s,t]` with `s < t` has
Poisson law with rate `α * (t - s)`. -/
theorem isPoissonProcess_of_textbook
    {N : NNReal → Ω → ℕ} {μ : Measure Ω} {α : NNReal}
    (hstochastic : IsStochasticProcess N)
    (hzero : N 0 = 0)
    (hmono : Monotone N)
    (hindep : HasIndepIncrements N μ)
    (hpoisson : ∀ ⦃s t : NNReal⦄, s < t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (α * (t - s))) μ) :
    IsPoissonProcess α μ N := by
  refine
    { stochastic := hstochastic
      zero := hzero
      mono := hmono
      indepIncrements := hindep
      poisson_increment := ?_ }
  intro s t hst
  -- Proof comment: split the nonstrict endpoint case into the strict textbook case and the
  -- degenerate zero-length increment.
  rcases lt_or_eq_of_le hst with hlt | rfl
  · exact hpoisson hlt
  · have hμ := hasIndepIncrements_isProbabilityMeasure hindep
    have hzeroLaw :
        HasLaw (fun _ : Ω ↦ (0 : ℕ)) (μ Set.univ • Measure.dirac 0) μ :=
      hasLaw_smul_dirac_of_ae_eq Filter.EventuallyEq.rfl
    simpa [hμ.measure_univ, poissonMeasureZeroEqDirac] using hzeroLaw

/-- Under a probability measure, a stochastic nondecreasing counting process starting at zero
with independent increments is Poisson with jump rate `θ` if the increment for every `s ≤ t`
has the law of the Poisson convolution semigroup of rate `θ` at time `t - s`. -/
theorem IsPoissonProcess.of_poissonConvolutionSemigroup
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : NNReal} {X : NNReal → Ω → ℕ}
    (hstochastic : IsStochasticProcess X) (hzero : X 0 = 0) (hmono : Monotone X)
    (hindep : HasIndepIncrements X μ)
    (hsemigroup : ∀ ⦃s t : NNReal⦄, s ≤ t →
      HasLaw (fun ω ↦ X t ω - X s ω) (poissonConvolutionSemigroup θ (t - s)) μ) :
    IsPoissonProcess θ μ X := by
  refine isPoissonProcess_of_textbook hstochastic hzero hmono hindep ?_
  intro s t hst
  simpa only [poissonConvolutionSemigroup_toMeasure] using hsemigroup (le_of_lt hst)

/-- The constant zero counting process is a Poisson process with intensity `0`. -/
instance IsPoissonProcess.instZeroProcess (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsPoissonProcess 0 μ (fun _ _ ↦ 0) := by
  -- Proof comment: the zero process satisfies the textbook axioms, and the bridge theorem handles
  -- the endpoint `s = t` case uniformly.
  refine isPoissonProcess_of_textbook
    (hstochastic := isStochasticProcess_const 0)
    (hzero := rfl)
    (hmono := monotone_const)
    (hindep := hasIndepIncrements_zero (μ := μ))
    (hpoisson := ?_)
  intro s t _
  -- Proof comment: every strict increment of the zero process is constant `0`, so its law is the
  -- zero-rate Poisson law.
  simpa using (hasLawZeroPoissonMeasureZero (μ := μ) (Ω := Ω))
