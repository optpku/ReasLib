/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.EmpiricalDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# The law of an empirical measure

A finite prefix of measurable samples on a finite alphabet defines a
measurable empirical measure, so its distribution is a law on probability
measures. For independent, identically distributed samples, evaluating
this law on a measurable set amounts to evaluating the product law of
the prefix on the tuples whose empirical measures lie in that set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [MeasurableSpace S]
variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

/-- The empirical-measure map is measurable for measurable coordinate maps into a finite discrete
alphabet. -/
theorem measurable_empiricalMeasure [Fintype S]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i)) := by
  have hPrefix :
      Measurable (fun ω : Ω ↦ fun i : Fin (Nat.succPNat n) ↦ X i ω) := by
    -- Proof comment: the finite prefix map is measurable coordinatewise, so the whole tuple map
    -- is measurable into the finite product.
    refine Measurable.of_eval (fun i ↦ ?_)
    simpa using hX (i : ℕ)
  have hTuple :
      Measurable (fun x : Fin (Nat.succPNat n) → S ↦ empiricalDistributionTuple x) := by
    -- Proof comment: on the finite discrete tuple space, every map into `ProbabilityMeasure S`
    -- is measurable.
    exact measurable_of_finite _
  -- Proof comment: the empirical measure is the composition of the measurable prefix tuple map
  -- with the deterministic tuple-level empirical-distribution constructor.
  have hComp := hTuple.comp hPrefix
  change Measurable (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i)) at hComp
  exact hComp

/-- The law under `P` of the empirical measure `ξ_n(X)` formed from `X 0` through `X n`. -/
noncomputable def empiricalMeasureLaw [Fintype S] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    ProbabilityMeasure (ProbabilityMeasure S) :=
  ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩
    (measurable_empiricalMeasure X hX n).aemeasurable

/-- Expanding `empiricalMeasureLaw P X hX n` gives the pushforward of `P` by the empirical-measure
map `empiricalDistribution (Nat.succPNat n) (fun i ↦ X i)`. -/
theorem empiricalMeasureLaw_def [Fintype S] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    empiricalMeasureLaw P X hX n =
      ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩
        (measurable_empiricalMeasure X hX n).aemeasurable := by
  -- Proof comment: `empiricalMeasureLaw` is defined as this pushforward, so unfolding the
  -- definition closes the goal.
  rfl

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
/-- Every finite prefix of the i.i.d. sample sequence has the product
law of the common one-letter marginal `μ`. -/
private theorem iidPrefixHasLawPi [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (n : ℕ) :
    HasLaw (fun ω : Ω ↦ fun i : Fin (n + 1) ↦ X i.1 ω)
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure S)) P := by
  have hX0Law : HasLaw (X 0) (μ : Measure S) P := by
    -- Proof comment: the common one-letter law is exactly the pushforward of `P` by `X 0`.
    refine ⟨(hX 0).aemeasurable, ?_⟩
    have hmap : ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (X 0) = μ :=
      hμ
    exact (ProbabilityMeasure.toMeasure_map
      (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (f := X 0)).symm.trans
      (congrArg ProbabilityMeasure.toMeasure hmap)
  have hPrefixIndep : iIndepFun (fun i : Fin (n + 1) ↦ X i.1) P := by
    -- Proof comment: independence of the full sequence restricts to the first `n + 1`
    -- coordinates.
    simpa using hindep.precomp Fin.val_injective
  have hPrefixLaw : ∀ i : Fin (n + 1), HasLaw (fun ω ↦ X i.1 ω) (μ : Measure S) P := by
    -- Proof comment: identical distribution transfers the law of `X 0` to each prefix
    -- coordinate.
    intro i
    exact (hident i.1).symm.hasLaw hX0Law
  exact hPrefixIndep.hasLaw_pi hPrefixLaw

/-- Evaluating `empiricalMeasureLaw` on a measurable set transports the
problem to the product law on the first `n + 1` coordinates. -/
theorem empiricalMeasureLaw_apply_eq_productLaw_preimage
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (s : Set (ProbabilityMeasure S)) (hs : MeasurableSet s) (n : ℕ) :
    ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s) =
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure S)))
        {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s} := by
  have hPrefix :
      Measurable (fun ω : Ω ↦ fun i : Fin (n + 1) ↦ X i.1 ω) := by
    -- Proof comment: the tuple of the first `n + 1` coordinates is measurable coordinatewise.
    refine Measurable.of_eval (fun i ↦ ?_)
    simpa using hX i.1
  have hTuple :
      Measurable (fun x : Fin (n + 1) → S ↦ empiricalDistributionTuple (n := Nat.succPNat n) x) := by
    -- Proof comment: the tuple space is finite, so every function out of it is measurable.
    exact measurable_of_finite _
  have hTarget :
      MeasurableSet {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s} :=
    hTuple hs
  have hLaw :=
    iidPrefixHasLawPi (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ n
  have hPrefixApply :
      P ((fun ω : Ω ↦ fun i : Fin (n + 1) ↦ X i.1 ω) ⁻¹'
          {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s}) =
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure S)))
          {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s} := by
    -- Proof comment: transport the measurable tuple event along the prefix law identified in
    -- `iidPrefixHasLawPi`.
    simpa [Measure.map_apply hPrefix hTarget] using
      congrArg
        (fun m : Measure (Fin (n + 1) → S) ↦
          m {x : Fin (n + 1) → S |
            empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s})
        hLaw.map_eq
  -- Move the law comparison to tuple preimages instead of codomain singletons
  -- in `ProbabilityMeasure S`; that avoids the measurable-singleton bottleneck entirely.
  calc
    ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s)
        = P ((fun ω : Ω ↦ empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) ⁻¹' s) := by
            rw [empiricalMeasureLaw_def]
            simpa using
              (ProbabilityMeasure.map_apply'
                ⟨P, inferInstance⟩
                ((measurable_empiricalMeasure X hX n).aemeasurable)
                hs)
    _ = P ((fun ω : Ω ↦ fun i : Fin (n + 1) ↦ X i.1 ω) ⁻¹'
          {x : Fin (n + 1) → S |
            empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s}) := by
            rfl
    _ = ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure S)))
          {x : Fin (n + 1) → S |
            empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s} := hPrefixApply

end ProbabilityTheory
