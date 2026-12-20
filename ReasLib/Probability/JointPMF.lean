/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Joint and conditional probability mass functions

The two marginals of a probability mass function on a product are its
pushforwards under the coordinate projections, with masses given by sums over
the corresponding fibers. A fiber of nonzero mass can be normalized to obtain
the conditional law of the other coordinate. The module gives Bayes' formula
for these conditional masses and the product and conditional-marginal
identities under independence.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

universe u v w

namespace PMF

variable {Ω : Type u} {α : Type v} {β : Type w}

/-- The joint mass at `(x, y)` agrees with the probability of the point event
`{ω | X ω = x ∧ Y ω = y}` when `(X, Y)` has law `joint.toMeasure` under `μ`. -/
theorem apply_pair_eq_measure
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : MeasureTheory.Measure Ω} {X : Ω → α} {Y : Ω → β}
    (joint : PMF (α × β))
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) joint.toMeasure μ)
    (x : α) (y : β) :
    joint (x, y) = μ {ω | X ω = x ∧ Y ω = y} := by
  -- Evaluate the law of `(X, Y)` on the singleton event `{(x, y)}`.
  have hSingleton :
      μ {ω | (X ω, Y ω) = (x, y)} = joint.toMeasure {(x, y)} :=
    hLaw.measure_eq (p := fun z ↦ z = (x, y)) (measurableSet_singleton (x, y))
  -- Rewrite the singleton mass of the PMF and simplify pair equality componentwise.
  rw [joint.toMeasure_apply_singleton (x, y) (measurableSet_singleton (x, y))] at hSingleton
  simpa [Prod.mk.injEq] using hSingleton.symm

end PMF

namespace ProbabilityTheory.JointPmf

variable {Ω : Type u} {α : Type v} {β : Type w}

/-- The first marginal PMF of a joint PMF on `α × β`. -/
@[expose]
def fstMarginal (joint : PMF (α × β)) : PMF α :=
  PMF.map Prod.fst joint

/-- The measure underlying `fstMarginal joint` is the pushforward of `joint.toMeasure`
along `Prod.fst`. -/
theorem fstMarginal_toMeasure [MeasurableSpace α] [MeasurableSpace β]
    (joint : PMF (α × β)) :
    (fstMarginal joint).toMeasure = joint.toMeasure.map Prod.fst := by
  exact (PMF.toMeasure_map Prod.fst joint measurable_fst).symm

/-- The pointwise formula for the first marginal, obtained by summing the joint mass over `y`. -/
theorem fstMarginal_apply (joint : PMF (α × β)) (x : α) :
    fstMarginal joint x = ∑' y, joint (x, y) := by
  -- Expand the mapped PMF and separate the product sum into `x` and `y` coordinates.
  rw [fstMarginal, PMF.map_apply, ENNReal.tsum_prod']
  -- Only the fiber with first coordinate equal to `x` survives.
  refine (tsum_eq_single x ?_).trans ?_
  · intro x' hx'
    rw [ENNReal.tsum_eq_zero]
    intro y
    have hxx' : x ≠ x' := fun h ↦ hx' h.symm
    simp [hxx']
  · simp

/-- The sum of the second-coordinate fiber `y ↦ joint (x, y)` equals the first marginal
at `x`. -/
theorem tsum_sndFiber_eq_fstMarginal (joint : PMF (α × β)) (x : α) :
    ∑' y, joint (x, y) = fstMarginal joint x := by
  exact (fstMarginal_apply joint x).symm

/-- A nonzero first marginal at `x` forces the second-coordinate fiber sum to be nonzero. -/
theorem tsum_sndFiber_ne_zero
    (joint : PMF (α × β)) (x : α) (hx : fstMarginal joint x ≠ 0) :
    ∑' y, joint (x, y) ≠ 0 := by
  rw [← fstMarginal_apply joint x]
  exact hx

/-- The second-coordinate fiber sum of a joint PMF at `x` is finite in `ℝ≥0∞`. -/
theorem tsum_sndFiber_ne_top (joint : PMF (α × β)) (x : α) :
    ∑' y, joint (x, y) ≠ ⊤ := by
  rw [← fstMarginal_apply joint x]
  exact (fstMarginal joint).apply_ne_top x

/-- The second marginal PMF of a joint PMF on `α × β`. -/
@[expose]
def sndMarginal (joint : PMF (α × β)) : PMF β :=
  PMF.map Prod.snd joint

/-- The measure underlying `sndMarginal joint` is the pushforward of `joint.toMeasure`
along `Prod.snd`. -/
theorem sndMarginal_toMeasure [MeasurableSpace α] [MeasurableSpace β]
    (joint : PMF (α × β)) :
    (sndMarginal joint).toMeasure = joint.toMeasure.map Prod.snd := by
  exact (PMF.toMeasure_map Prod.snd joint measurable_snd).symm

/-- The pointwise formula for the second marginal, obtained by summing the joint mass over `x`. -/
theorem sndMarginal_apply (joint : PMF (α × β)) (y : β) :
    sndMarginal joint y = ∑' x, joint (x, y) := by
  -- Expand the mapped PMF and separate the product sum into `x` and `y` coordinates.
  rw [sndMarginal, PMF.map_apply, ENNReal.tsum_prod']
  -- Only the fiber with second coordinate equal to `y` survives.
  congr 1
  funext x
  refine (tsum_eq_single y ?_).trans ?_
  · intro y' hy'
    have hyy' : y ≠ y' := fun h ↦ hy' h.symm
    simp [hyy']
  · simp

open MeasureTheory

/-- If the pair of independent random variables `X` and `Y` under the probability measure `μ`
has law `joint.toMeasure`, this joint law is the product of the two marginal PMF laws. -/
theorem toMeasure_eq_prod_of_indepFun
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β}
    (joint : PMF (α × β))
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) joint.toMeasure μ)
    (hIndep : ProbabilityTheory.IndepFun X Y μ) :
    joint.toMeasure = (fstMarginal joint).toMeasure.prod (sndMarginal joint).toMeasure := by
  have hfstJoint :
      ProbabilityTheory.HasLaw Prod.fst (fstMarginal joint).toMeasure joint.toMeasure := by
    exact ⟨measurable_fst.aemeasurable, (fstMarginal_toMeasure joint).symm⟩
  have hsndJoint :
      ProbabilityTheory.HasLaw Prod.snd (sndMarginal joint).toMeasure joint.toMeasure := by
    exact ⟨measurable_snd.aemeasurable, (sndMarginal_toMeasure joint).symm⟩
  have hfst : ProbabilityTheory.HasLaw X (fstMarginal joint).toMeasure μ := by
    have hfstComp := hfstJoint.comp hLaw
    change ProbabilityTheory.HasLaw (fun ω ↦ X ω) (fstMarginal joint).toMeasure μ at hfstComp
    exact hfstComp
  have hsnd : ProbabilityTheory.HasLaw Y (sndMarginal joint).toMeasure μ := by
    have hsndComp := hsndJoint.comp hLaw
    change ProbabilityTheory.HasLaw (fun ω ↦ Y ω) (sndMarginal joint).toMeasure μ at hsndComp
    exact hsndComp
  have hProd :
      ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω))
        ((fstMarginal joint).toMeasure.prod (sndMarginal joint).toMeasure) μ :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mp hIndep
  calc
    joint.toMeasure = Measure.map (fun ω ↦ (X ω, Y ω)) μ := hLaw.map_eq.symm
    _ = (fstMarginal joint).toMeasure.prod (sndMarginal joint).toMeasure := hProd.map_eq

/-- If the pair of independent random variables `X` and `Y` under the probability measure `μ`
has law `joint.toMeasure` and both coordinate spaces have measurable singletons, evaluating
the product law on a singleton gives `joint (x, y) = fstMarginal joint x * sndMarginal joint y`. -/
theorem apply_eq_mul_of_indepFun
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β}
    (joint : PMF (α × β))
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) joint.toMeasure μ)
    (hIndep : ProbabilityTheory.IndepFun X Y μ)
    (x : α) (y : β) :
    joint (x, y) = fstMarginal joint x * sndMarginal joint y := by
  have h :=
    congrArg
      (fun ν : Measure (α × β) ↦ ν {(x, y)})
      (toMeasure_eq_prod_of_indepFun joint hLaw hIndep)
  rw [joint.toMeasure_apply_singleton (x, y) (measurableSet_singleton (x, y)),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    (fstMarginal joint).toMeasure_apply_singleton x (measurableSet_singleton x),
    (sndMarginal joint).toMeasure_apply_singleton y (measurableSet_singleton y)] at h
  exact h

/-- The conditional PMF on the second coordinate given that the first coordinate is `x`,
assuming the first marginal at `x` is nonzero. -/
@[expose]
def condSndGivenFst (joint : PMF (α × β)) (x : α) (hx : fstMarginal joint x ≠ 0) : PMF β :=
  PMF.normalize
    (fun y ↦ joint (x, y))
    (by rw [← fstMarginal_apply joint x]; exact hx)
    (by rw [← fstMarginal_apply joint x]; exact (fstMarginal joint).apply_ne_top x)

/-- The conditional mass at `y` given first coordinate `x` is the joint mass at `(x, y)`
divided by the first marginal at `x`. -/
theorem condSndGivenFst_apply
    (joint : PMF (α × β)) (x : α) (hx : fstMarginal joint x ≠ 0) (y : β) :
    condSndGivenFst joint x hx y = joint (x, y) / fstMarginal joint x := by
  -- Expand the normalization and identify its normalizing constant with the first marginal.
  rw [condSndGivenFst, PMF.normalize_apply, ← fstMarginal_apply joint x, div_eq_mul_inv]

/-- A nonzero second marginal forces the `x`-fiber sum at `y` to be nonzero. -/
theorem tsum_fstFiber_ne_zero
    (joint : PMF (α × β)) (y : β) (hy : sndMarginal joint y ≠ 0) :
    ∑' x, joint (x, y) ≠ 0 := by
  rw [← sndMarginal_apply joint y]
  exact hy

/-- The `x`-fiber sum of a joint PMF is finite in `ℝ≥0∞`. -/
theorem tsum_fstFiber_ne_top (joint : PMF (α × β)) (y : β) :
    ∑' x, joint (x, y) ≠ ⊤ := by
  rw [← sndMarginal_apply joint y]
  exact (sndMarginal joint).apply_ne_top y

/-- The conditional PMF of `X` given the event `Y = y`, assuming the second marginal at `y`
is nonzero. -/
@[expose]
def condFstGivenSnd (joint : PMF (α × β)) (y : β) (hy : sndMarginal joint y ≠ 0) : PMF α :=
  PMF.normalize
    (fun x ↦ joint (x, y))
    (tsum_fstFiber_ne_zero joint y hy)
    (tsum_fstFiber_ne_top joint y)

/-- When the second marginal at `y` is nonzero, the conditional mass at `x` given `Y = y`
is the joint mass at `(x, y)` divided by the second marginal at `y`. -/
theorem condFstGivenSnd_apply
    (joint : PMF (α × β)) (y : β) (hy : sndMarginal joint y ≠ 0) (x : α) :
    condFstGivenSnd joint y hy x = joint (x, y) / sndMarginal joint y := by
  rw [condFstGivenSnd, PMF.normalize_apply, ← sndMarginal_apply joint y, div_eq_mul_inv]

/-- Discrete Bayes rule for a joint PMF `joint` on `α × β`. If the first marginal at `x`
and the second marginal at `y` are nonzero, the conditional mass at `x` given `y` equals
the conditional mass at `y` given `x` times the first marginal at `x`, divided by the
second marginal at `y`. -/
theorem condFstGivenSnd_apply_bayes
    (joint : PMF (α × β)) (x : α) (y : β)
    (hy : sndMarginal joint y ≠ 0) (hx : fstMarginal joint x ≠ 0) :
    condFstGivenSnd joint y hy x =
      (condSndGivenFst joint x hx y * fstMarginal joint x) / sndMarginal joint y := by
  rw [condFstGivenSnd_apply, condSndGivenFst_apply]
  rw [ENNReal.div_mul_cancel hx ((fstMarginal joint).apply_ne_top x)]

/-- If independent random variables `X` and `Y` under the probability measure `μ`
have joint law `joint.toMeasure`, then at any `x` with nonzero first marginal mass,
the conditional mass of `Y` at each `y` given `X = x` equals the second marginal mass at `y`. -/
theorem condSndGivenFst_apply_eq_sndMarginal_of_indepFun
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β}
    (joint : PMF (α × β))
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) joint.toMeasure μ)
    (hIndep : ProbabilityTheory.IndepFun X Y μ)
    (x : α) (hx : fstMarginal joint x ≠ 0) (y : β) :
    condSndGivenFst joint x hx y = sndMarginal joint y := by
  rw [condSndGivenFst_apply, apply_eq_mul_of_indepFun joint hLaw hIndep]
  have hcancel : sndMarginal joint y * fstMarginal joint x / fstMarginal joint x =
      sndMarginal joint y := by
    exact ENNReal.mul_div_cancel_right hx ((fstMarginal joint).apply_ne_top x)
  simpa [mul_comm] using hcancel

/-- If independent random variables `X` and `Y` under the probability measure `μ`
have joint law `joint.toMeasure`, then at any `x` with nonzero first marginal mass,
the conditional PMF of `Y` given `X = x` equals the second marginal PMF. -/
theorem condSndGivenFst_eq_sndMarginal_of_indepFun
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β}
    (joint : PMF (α × β))
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) joint.toMeasure μ)
    (hIndep : ProbabilityTheory.IndepFun X Y μ)
    (x : α) (hx : fstMarginal joint x ≠ 0) :
    condSndGivenFst joint x hx = sndMarginal joint :=
  PMF.ext fun y ↦ condSndGivenFst_apply_eq_sndMarginal_of_indepFun joint hLaw hIndep x hx y

end ProbabilityTheory.JointPmf
