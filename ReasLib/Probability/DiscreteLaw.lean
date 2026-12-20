/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Discrete laws and probability mass functions

A random variable has a discrete law when its distribution is represented
by a probability mass function. On a space with measurable singletons,
the canonical mass at a point is the measure of its fiber. These masses
sum to one and give a weighted-sum formula for the expectation of an
integrable real variable.

Measurable maps push the mass function forward, and a finite independent
family with a discrete joint law has joint masses given by products of
the marginal masses. The module also realizes finite probability vectors
as common laws of i.i.d. sequences and recovers a mass function from any
measurable natural-number-valued random variable.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A random variable `X` has a discrete law under `μ` if its law is the measure associated to a
probability mass function on its codomain. -/
@[expose]
def HasDiscreteLaw (μ : Measure Ω) (X : Ω → α) : Prop :=
  ∃ p : PMF α, HasLaw X p.toMeasure μ

/-- Discreteness of the law of `X` under `μ` is equivalent to the existence of a probability mass
function whose associated measure is the law of `X`. -/
theorem hasDiscreteLaw_iff {μ : Measure Ω} {X : Ω → α} :
    HasDiscreteLaw μ X ↔ ∃ p : PMF α, HasLaw X p.toMeasure μ :=
  Iff.rfl

namespace HasDiscreteLaw

variable [MeasurableSingletonClass α] {μ : Measure Ω} {X : Ω → α}

/-- For `X` with a discrete law under `μ` and measurable singletons in its codomain, the
canonical probability mass function assigns to each point the measure of its fiber under `X`. -/
@[expose]
noncomputable def pmf (hX : HasDiscreteLaw μ X) : PMF α :=
  ⟨fun x ↦ μ {ω | X ω = x}, by
    rcases hasDiscreteLaw_iff.mp hX with ⟨p, hp⟩
    have hmass : (fun x ↦ μ {ω | X ω = x}) = (p : α → ℝ≥0∞) := by
      funext x
      exact (hp.measure_eq (p := fun y ↦ y = x) (measurableSet_singleton x)).trans
        (p.toMeasure_apply_singleton x (measurableSet_singleton x))
    rw [hmass]
    exact p.hasSum_coe_one⟩

/-- If `X` has a discrete law under `μ`, the measure associated to its recovered probability
mass function is the law of `X`. -/
theorem hasLaw_pmf (hX : HasDiscreteLaw μ X) : HasLaw X hX.pmf.toMeasure μ := by
  obtain ⟨p, hp⟩ := hasDiscreteLaw_iff.mp hX
  have heq : hX.pmf = p := by
    apply PMF.ext
    intro x
    change μ {ω | X ω = x} = p x
    exact (hp.measure_eq (p := fun y ↦ y = x) (measurableSet_singleton x)).trans
      (p.toMeasure_apply_singleton x (measurableSet_singleton x))
  rw [heq]
  exact hp

/-- Applying a measurable map `g` to a variable `X` with a discrete law pushes its canonical
probability mass function forward by `PMF.map g`. -/
theorem hasLaw_pmf_map {β : Type*} [MeasurableSpace β]
    (hX : HasDiscreteLaw μ X) {g : α → β} (hg : Measurable g) :
    HasLaw (g ∘ X) (PMF.map g hX.pmf).toMeasure μ :=
  (HasLaw.mk hg.aemeasurable (PMF.toMeasure_map g hX.pmf hg)).comp hX.hasLaw_pmf

/-- The recovered probability mass at `x` is the probability of the event `X = x` under `μ`. -/
theorem pmf_apply (hX : HasDiscreteLaw μ X) (x : α) :
    hX.pmf x = μ {ω | X ω = x} :=
  rfl

/-- If `X` has a discrete law in a countable dependent product with measurable coordinate
singletons, its recovered mass at `x` is the probability that all coordinates equal those of
`x`. -/
theorem pmf_apply_pi {ι : Type*} [Countable ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Y : Ω → ∀ i, β i} (hY : HasDiscreteLaw μ Y) (x : ∀ i, β i) :
    hY.pmf x = μ {ω | ∀ i, Y ω i = x i} := by
  simp only [pmf_apply, funext_iff]

/-- The pushforward of `μ` by a variable `X` with a discrete law on a space with measurable
singletons is the measure of its recovered probability mass function. -/
theorem map_eq_pmf (hX : HasDiscreteLaw μ X) : Measure.map X μ = hX.pmf.toMeasure :=
  hX.hasLaw_pmf.map_eq

/-- If `X` has a discrete law under `μ` and its codomain has measurable singletons, the measures
of the fibers of `X` sum to `1`. -/
theorem hasSum_measure_fiber (hX : HasDiscreteLaw μ X) :
    HasSum (fun x : α ↦ μ {ω | X ω = x}) 1 :=
  hX.pmf.hasSum_coe_one

/-- The expectation of an integrable real random variable with a discrete law is the sum of its
values weighted by the point masses of its canonical probability mass function. -/
theorem integral_eq_tsum {Y : Ω → ℝ} (hY : HasDiscreteLaw μ Y) (h_int : Integrable Y μ) :
    μ[Y] = ∑' x : ℝ, x * (hY.pmf x).toReal := by
  have h_ident : IdentDistrib Y id μ hY.pmf.toMeasure :=
    hY.hasLaw_pmf.identDistrib HasLaw.id
  have h_int_pmf : Integrable id hY.pmf.toMeasure := h_ident.integrable_iff.mp h_int
  rw [hY.hasLaw_pmf.integral_eq]
  simpa [smul_eq_mul, mul_comm] using PMF.integral_eq_tsum hY.pmf id h_int_pmf

end HasDiscreteLaw

section Pi

variable {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {μ : Measure Ω} {X : ∀ i, Ω → β i}

/-- The canonical joint probability mass function of a finite independent family with a
discrete joint law induces the product of the measures of its coordinate marginal PMFs. -/
theorem iIndepFun.pmf_toMeasure_eq_pi_map (h : iIndepFun X μ)
    (hX : HasDiscreteLaw μ (fun ω i ↦ X i ω)) :
    hX.pmf.toMeasure = Measure.pi (fun i ↦ (PMF.map (Function.eval i) hX.pmf).toMeasure) :=
  hX.map_eq_pmf.symm.trans
    (h.hasLaw_pi (fun i ↦ hX.hasLaw_pmf_map (measurable_pi_apply i))).map_eq

/-- At every tuple `x`, the canonical joint mass of a finite independent family with discrete
joint law is the product of the coordinate marginal masses at `x i`. -/
theorem iIndepFun.pmf_apply_eq_prod_map_eval (h : iIndepFun X μ)
    (hX : HasDiscreteLaw μ (fun ω i ↦ X i ω)) (x : ∀ i, β i) :
    hX.pmf x = ∏ i, PMF.map (Function.eval i) hX.pmf (x i) := by
  calc
    hX.pmf x = hX.pmf.toMeasure {x} :=
      (hX.pmf.toMeasure_apply_singleton x (measurableSet_singleton x)).symm
    _ = ∏ i, (PMF.map (Function.eval i) hX.pmf).toMeasure {x i} := by
      rw [h.pmf_toMeasure_eq_pi_map hX, Measure.pi_singleton]
    _ = ∏ i, PMF.map (Function.eval i) hX.pmf (x i) :=
      Finset.prod_congr rfl fun i _ ↦
        (PMF.map (Function.eval i) hX.pmf).toMeasure_apply_singleton (x i)
          (measurableSet_singleton (x i))

end Pi

universe u

/-- A normalized probability vector on a finite state space with measurable singletons is
the common law of a mutually independent sequence of measurable random variables on a
probability space. -/
theorem exists_nat_iid_ofFintype
    {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (p : E → ENNReal) (hp : Finset.univ.sum p = 1) :
    ∃ Ω : Type u, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ X : ℕ → Ω → E,
      (∀ n, Measurable (X n)) ∧
        (∀ n, HasLaw (X n) (PMF.ofFintype p hp).toMeasure P) ∧
        iIndepFun X P ∧
        IsProbabilityMeasure P := by
  exact exists_iid ℕ (PMF.ofFintype p hp).toMeasure

/-- If the law of `X` under `P` is given by the normalized finite probability vector `p`,
the event `X = e` has mass `p e` for each measurable singleton `{e}`. -/
theorem HasLaw.preimage_singleton_eq_ofFintype
    {Ω : Type u} {E : Type u} [MeasurableSpace Ω] [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {P : Measure Ω} {X : Ω → E}
    {p : E → ENNReal} {hp : Finset.univ.sum p = 1}
    (hX : HasLaw X (PMF.ofFintype p hp).toMeasure P) (e : E) :
    P (X ⁻¹' {e}) = p e := by
  calc
    P (X ⁻¹' {e}) = (PMF.ofFintype p hp).toMeasure {e} :=
      hX.measure_eq (p := fun y ↦ y = e) (measurableSet_singleton e)
    _ = PMF.ofFintype p hp e :=
      (PMF.ofFintype p hp).toMeasure_apply_singleton e (measurableSet_singleton e)
    _ = p e := PMF.ofFintype_apply hp e

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `PMF` associated to an `ℕ`-valued measurable random variable under a probability measure. -/
@[expose]
noncomputable def natLawPMF (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hX : Measurable X) : PMF ℕ :=
  (P.map X).toPMF (h := Measure.isProbabilityMeasure_map hX.aemeasurable)

/-- The measure associated to `natLawPMF` is the pushforward law of the random
variable. -/
theorem natLawPMF_toMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (hX : Measurable X) :
    (natLawPMF P X hX).toMeasure = P.map X := by
  -- Unfold the `PMF` built from the pushforward law and simplify `toPMF.toMeasure`.
  unfold natLawPMF
  exact @Measure.toPMF_toMeasure ℕ _ _ _ (P.map X)
    (Measure.isProbabilityMeasure_map hX.aemeasurable)

end

end ProbabilityTheory
