/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Distributions.PoissonDifference
public import ReasLib.Probability.Process.Poisson

import ReasLib.Probability.Independence.Measurable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Continuous-time symmetric random walk on the integers

The walk starts at zero and has independent increments. Over an interval of length
`t`, an increment has the law of the difference of two independent Poisson
variables with mean `t / 2`. The same law describes the position at time `t`.

The pointwise difference of two independent Poisson processes of rate `1 / 2`
realizes such a walk.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

@[expose] public section

open MeasureTheory
open scoped ProbabilityTheory NNReal ENNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A continuous-time symmetric random walk on `ℤ` has measurable coordinates,
starts at zero, has independent increments, and has the symmetric Poisson-difference
increment law with right and left jump rates `1 / 2`. -/
structure IsContinuousTimeSymmetricRandomWalk
    (μ : Measure Ω) (X : NNReal → Ω → ℤ) : Prop where
  /-- The walk is a stochastic process. -/
  stochastic : IsStochasticProcess X
  /-- The walk starts from the origin. -/
  zero : X 0 = 0
  /-- The walk has independent increments. -/
  indepIncrements : HasIndepIncrements X μ
  /-- The increment over `(s,t]` has the canonical symmetric continuous-time random-walk law. -/
  increment_law :
    ∀ ⦃s t : NNReal⦄, s ≤ t →
      HasLaw
        (fun ω ↦ X t ω - X s ω)
        (symmetricPoissonDifferenceLaw (t - s))
        μ

namespace IsContinuousTimeSymmetricRandomWalk

/-- Every time slice of a continuous-time symmetric random walk is measurable. -/
theorem measurable
    {μ : Measure Ω} {X : NNReal → Ω → ℤ}
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) (t : NNReal) :
    Measurable (X t) :=
  hX.stochastic t

/-- The increment law forces the underlying measure of a continuous-time symmetric random walk to
be a probability measure. -/
theorem isProbabilityMeasure
    {μ : Measure Ω} {X : NNReal → Ω → ℤ}
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) :
    IsProbabilityMeasure μ := by
  exact (hX.increment_law (show (0 : NNReal) ≤ 1 by norm_num)).isProbabilityMeasure

/-- The sampling measure of a continuous-time symmetric random walk, bundled as a
probability measure using the normalization forced by its increment laws. -/
def probabilityMeasure {μ : Measure Ω} {X : NNReal → Ω → ℤ}
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) : ProbabilityMeasure Ω :=
  ⟨μ, hX.isProbabilityMeasure⟩

/-- The one-time marginal `X t` of a continuous-time symmetric random
walk has the canonical difference-of-Poisson increment law at time `t`. -/
theorem hasLaw_position
    {μ : Measure Ω} {X : NNReal → Ω → ℤ}
    (hX : IsContinuousTimeSymmetricRandomWalk μ X) (t : NNReal) :
    HasLaw (X t) (symmetricPoissonDifferenceLaw t) μ := by
  -- Proof comment: specialize the increment law to the interval `(0, t]` and rewrite the start
  -- point `X 0` to `0`.
  simpa [hX.zero] using
    (show
      HasLaw
        (fun ω ↦ X t ω - X 0 ω)
        (symmetricPoissonDifferenceLaw (t - 0))
        μ from
      hX.increment_law (show (0 : NNReal) ≤ t from bot_le))

/-- The pointwise difference of two independent Poisson paths of rate `1 / 2`
is a continuous-time symmetric random walk. -/
theorem of_eq_poissonDifference
    (μ : Measure Ω) (X : NNReal → Ω → ℤ)
    {Nright Nleft : NNReal → Ω → ℕ}
    (hNright : IsPoissonProcess (1 / 2 : NNReal) μ Nright)
    (hNleft : IsPoissonProcess (1 / 2 : NNReal) μ Nleft)
    (hindep : IndepFun (fun ω t ↦ Nright t ω) (fun ω t ↦ Nleft t ω) μ)
    (hX : X = fun t ω ↦ (Nright t ω : ℤ) - Nleft t ω) :
    IsContinuousTimeSymmetricRandomWalk μ X := by
  refine
    { stochastic := ?_
      zero := ?_
      indepIncrements := ?_
      increment_law := ?_ }
  · intro t
    -- Proof comment: each coordinate of the difference process is measurable because both Poisson
    -- coordinates are measurable and `ℤ` is a countable measurable space.
    have hCastNatInt : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
    let hRight : Measurable fun ω ↦ (Nright t ω : ℤ) :=
      hCastNatInt.comp (hNright.stochastic t)
    let hLeft : Measurable fun ω ↦ (Nleft t ω : ℤ) :=
      hCastNatInt.comp (hNleft.stochastic t)
    rw [hX]
    exact hRight.sub hLeft
  · -- Proof comment: both Poisson coordinates start from `0`, so the difference process does as
    -- well.
    funext ω
    simp [hX, hNright.zero, hNleft.zero]
  · refine HasIndepIncrements.of_nat ?_
    intro t ht _htconst
    let Rinc : ℕ → Ω → ℕ := fun i ω ↦ Nright (t (i + 1)) ω - Nright (t i) ω
    let Linc : ℕ → Ω → ℕ := fun i ω ↦ Nleft (t (i + 1)) ω - Nleft (t i) ω
    let Δ : ℕ → Ω → ℤ := fun i ω ↦ (Rinc i ω : ℤ) - Linc i ω
    have hRindep : iIndepFun Rinc μ := by
      simpa [Rinc] using hNright.indepIncrements.nat (t := t) ht
    have hLindep : iIndepFun Linc μ := by
      simpa [Linc] using hNleft.indepIncrements.nat (t := t) ht
    have hRmeas : ∀ i, AEMeasurable (Rinc i) μ := fun i ↦
      ((hNright.stochastic (t (i + 1))).sub (hNright.stochastic (t i))).aemeasurable
    have hLmeas : ∀ i, AEMeasurable (Linc i) μ := fun i ↦
      ((hNleft.stochastic (t (i + 1))).sub (hNleft.stochastic (t i))).aemeasurable
    let incSeq : (NNReal → ℕ) → ℕ → ℕ := fun f i ↦ f (t (i + 1)) - f (t i)
    have hIncSeqMeas : Measurable incSeq := by
      refine measurable_pi_lambda _ fun i ↦ ?_
      exact (measurable_pi_apply (t (i + 1))).sub (measurable_pi_apply (t i))
    have hIncSeqIndep :
        IndepFun (fun ω i ↦ Rinc i ω) (fun ω i ↦ Linc i ω) μ := by
      exact hindep.comp hIncSeqMeas hIncSeqMeas
    have hPair :
        iIndepFun (fun i ω ↦ (Rinc i ω, Linc i ω)) μ :=
      iIndepFun.prodMk_of_indepFun
        (μ := ProbabilityMeasure.toMeasure ⟨μ, hNright.isProbabilityMeasure⟩)
        hRindep hRmeas hLindep hLmeas hIncSeqIndep
    have hDelta : iIndepFun Δ μ :=
      hPair.comp (fun _ ↦ fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)
        (fun _ ↦ measurable_of_countable _)
    -- Proof comment: monotonicity of the Poisson coordinates identifies the `ℤ`-valued increment
    -- of the difference process with the difference of the two nonnegative increment counts.
    convert hDelta using 1
    funext i ω
    have hRmono : Nright (t i) ω ≤ Nright (t (i + 1)) ω := hNright.mono (ht (Nat.le_succ i)) ω
    have hLmono : Nleft (t i) ω ≤ Nleft (t (i + 1)) ω := hNleft.mono (ht (Nat.le_succ i)) ω
    simp [Δ, Rinc, Linc, hX, Int.ofNat_sub hRmono, Int.ofNat_sub hLmono, sub_eq_add_neg]
    abel
  · intro s t hst
    let Rinc : Ω → ℕ := fun ω ↦ Nright t ω - Nright s ω
    let Linc : Ω → ℕ := fun ω ↦ Nleft t ω - Nleft s ω
    have hRlaw :
        HasLaw Rinc (poissonMeasure ((t - s) / 2)) μ := by
      simpa [Rinc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (hNright.poisson_increment hst)
    have hLlaw :
        HasLaw Linc (poissonMeasure ((t - s) / 2)) μ := by
      simpa [Linc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (hNleft.poisson_increment hst)
    have hIncIndep : Rinc ⟂ᵢ[μ] Linc := by
      let inc : (NNReal → ℕ) → ℕ := fun f ↦ f t - f s
      have hIncMeas : Measurable inc := (measurable_pi_apply t).sub (measurable_pi_apply s)
      exact hindep.comp hIncMeas hIncMeas
    have hPairLaw : HasLaw (fun ω ↦ (Rinc ω, Linc ω))
        ((poissonMeasure ((t - s) / 2)).prod (poissonMeasure ((t - s) / 2))) μ :=
      IndepFun.hasLaw_prod (P := ProbabilityMeasure.toMeasure ⟨μ, hNright.isProbabilityMeasure⟩)
        hRlaw hLlaw hIncIndep
    rw [symmetricPoissonDifferenceLaw, poissonDifferenceLaw_eq_map_prod]
    let sub : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
    have hSubLaw : HasLaw sub (Measure.map sub
        ((poissonMeasure ((t - s) / 2)).prod (poissonMeasure ((t - s) / 2))))
        ((poissonMeasure ((t - s) / 2)).prod (poissonMeasure ((t - s) / 2))) :=
      ⟨(measurable_of_countable _).aemeasurable, rfl⟩
    have hIncEq : sub ∘ (fun ω ↦ (Rinc ω, Linc ω)) = fun ω ↦ X t ω - X s ω := by
      funext ω
      have hRmono := hNright.mono hst ω
      have hLmono := hNleft.mono hst ω
      simp [sub, Rinc, Linc, hX, Int.ofNat_sub hRmono, Int.ofNat_sub hLmono]
      abel
    rw [← hIncEq]
    exact hSubLaw.comp hPairLaw

end IsContinuousTimeSymmetricRandomWalk

end ProbabilityTheory
