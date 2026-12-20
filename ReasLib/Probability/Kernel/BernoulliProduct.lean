/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Kernel.IndepFun
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The Bernoulli product kernel

A parameter in the unit interval determines the joint law of a finite vector
of independent Bernoulli trials with that success probability. These laws form
a Markov kernel. Combining the kernel with the uniform parameter law gives a
joint law whose second marginal is the uniform mixture of the product laws.
For a uniform parameter and a Boolean vector with the required conditional
independence and Bernoulli marginals, the regular conditional law of the vector
agrees almost everywhere with this kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 8 and 14.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal ProbabilityTheory unitInterval
open unitInterval

/-- The law of `n` independent Boolean trials with common success probability `p`. -/
@[expose] noncomputable def bernoulliProductMeasure (n : ℕ) (p : ↑I) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦
    bernoulliMeasure true false p

/-- Reflection on `[0,1]` rewrites the complementary Bernoulli mass as
the reflected parameter `σ p`. -/
private lemma one_sub_toNNReal_eq_toNNReal_symm (p : ↑I) :
    1 - toNNReal p = toNNReal (σ p) := by
  -- The involution `σ` exchanges the two coordinates in the identity `p + (1 - p) = 1`.
  apply tsub_eq_of_eq_add
  rw [unitInterval.toNNReal_symm_add_toNNReal]

/-- The Bernoulli atom masses on `Bool` vary measurably with the
parameter `p ∈ [0,1]`. -/
private lemma measurable_bernoulliAtom (b : Bool) :
    Measurable
      (fun p : ↑I ↦ bernoulliMeasure true false p {b}) := by
  have hatom :
      (fun p : ↑I ↦ bernoulliMeasure true false p {b}) =
        (fun p : ↑I ↦ _root_.cond b (↑(toNNReal p) : ℝ≥0∞) ↑((1 - toNNReal p) : NNReal)) := by
    classical
    funext p
    cases b with
    | false =>
        simpa [Bool.cond_false, one_sub_toNNReal_eq_toNNReal_symm] using
          (bernoulliMeasure_apply (x := true) (y := false) p (measurableSet_singleton false))
    | true =>
        simpa [Bool.cond_true] using
          (bernoulliMeasure_apply (x := true) (y := false) p (measurableSet_singleton true))
  rw [hatom]
  cases b with
  | false =>
      -- Rewrite the `false` atom through the reflection `σ` so that only `toNNReal` remains.
      simpa only [Bool.cond_false, one_sub_toNNReal_eq_toNNReal_symm, Function.comp_def] using
        (measurable_coe_nnreal_ennreal.comp
          (unitInterval.toNNReal_continuous.measurable.comp unitInterval.measurable_symm))
  | true =>
      -- The `true` atom is exactly the parameter `p`.
      simpa only [Bool.cond_true, Function.comp_def] using
        (measurable_coe_nnreal_ennreal.comp unitInterval.toNNReal_continuous.measurable)

/-- The mass of each singleton in `{0,1}^n` is a measurable function of
the Bernoulli parameter. -/
private lemma measurable_bernoulliProductMeasure_singleton (n : ℕ) (ω : Fin n → Bool) :
    Measurable (fun p : ↑I ↦ bernoulliProductMeasure n p {ω}) := by
  -- Rewrite singleton masses of the product measure as a finite product of coordinate atom masses.
  simp only [bernoulliProductMeasure, Measure.pi_singleton]
  exact
    (Finset.measurable_prod (s := Finset.univ) fun i _ ↦ measurable_bernoulliAtom (ω i))

/-- Every measurable set in `{0,1}^n` has measurable mass under the
Bernoulli product family. -/
private lemma measurable_bernoulliProductMeasure_apply (n : ℕ) (s : Set (Fin n → Bool)) :
    Measurable (fun p : ↑I ↦ bernoulliProductMeasure n p s) := by
  -- After decomposing `s` into finitely many atoms, measurability follows from finite sums.
  have hsum :
      (fun p : ↑I ↦ bernoulliProductMeasure n p s) =
        fun p : ↑I ↦ Finset.sum (s.toFinite.toFinset) fun ω ↦ bernoulliProductMeasure n p {ω} := by
    funext p
    simpa only [Set.Finite.coe_toFinset] using
      (sum_measure_singleton (μ := bernoulliProductMeasure n p) (s := s.toFinite.toFinset)).symm
  rw [hsum]
  exact Finset.measurable_sum (s := s.toFinite.toFinset) fun ω _ ↦
    measurable_bernoulliProductMeasure_singleton n ω

/-- The family of Bernoulli product measures depends measurably on the parameter
`p ∈ [0,1]`, so it defines a stochastic kernel from `[0,1]` to `{0,1}^n`. -/
-- Proof sketch: On the finite space `Fin n → Bool`, it is enough to check measurability of the
-- mass of each measurable set, and those masses are finite polynomial expressions in `p`.
theorem measurable_bernoulliProductMeasure (n : ℕ) : Measurable (bernoulliProductMeasure n) := by
  -- Measure-valued measurability reduces to measurability of every measurable set mass.
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  exact measurable_bernoulliProductMeasure_apply n s

/-- The stochastic kernel sending `p ∈ [0,1]` to the `n`-fold Bernoulli product law with
success probability `p`. -/
@[expose] noncomputable def Kernel.bernoulliProduct (n : ℕ) : Kernel ↑I (Fin n → Bool) :=
  ⟨bernoulliProductMeasure n, measurable_bernoulliProductMeasure n⟩

/-- At parameter `p`, `Kernel.bernoulliProduct n` is the Bernoulli product measure on `Fin n → Bool`
with success probability `p`. -/
@[simp]
theorem Kernel.bernoulliProduct_apply (n : ℕ) (p : ↑I) :
    Kernel.bernoulliProduct n p =
      Measure.pi fun _ : Fin n ↦
        bernoulliMeasure true false p :=
  rfl

/-- The joint measure obtained by choosing a uniform parameter `p ∈ [0,1]`
and, conditionally on `p`, sampling `n` independent Bernoulli variables with success probability
`p`. Here `{0,1}^n` is represented by `Fin n → Bool`. -/
@[expose] noncomputable def uniformBernoulliProductJoint (n : ℕ) : Measure (↑I × (Fin n → Bool)) :=
  (volume : Measure ↑I) ⊗ₘ Kernel.bernoulliProduct n

/-- The Bernoulli product family defines a Markov kernel from `[0,1]` to `{0,1}^n`. -/
-- Proof sketch: Each fiber is a product of probability measures on `Bool`, so every fiber has
-- total mass `1`; the kernel measurability is exactly `measurable_bernoulliProductMeasure`.
instance Kernel.isMarkovKernel_bernoulliProduct (n : ℕ) :
    IsMarkovKernel (Kernel.bernoulliProduct n) := by
  refine ⟨fun p ↦ ?_⟩
  simpa [Kernel.bernoulliProduct_apply] using
    (inferInstance : IsProbabilityMeasure
      (Measure.pi fun _ : Fin n ↦
        bernoulliMeasure true false p))

/-- The first coordinate under the joint mixture law is uniformly distributed on `[0,1]`. -/
-- Proof sketch: The first marginal of a composition-product `μ ⊗ₘ κ` is `μ`, so the first
-- coordinate has law `volume` on the unit interval.
theorem hasLaw_fst_uniformBernoulliProductJoint (n : ℕ) :
    HasLaw Prod.fst (volume : Measure ↑I) (uniformBernoulliProductJoint n) where
  map_eq := by
    change (uniformBernoulliProductJoint n).fst = (volume : Measure ↑I)
    exact Measure.fst_compProd (volume : Measure ↑I) (Kernel.bernoulliProduct n)

/-- The uniform Bernoulli joint measure is a probability measure. -/
-- Proof sketch: `volume` on the unit interval is a probability measure, and the previous theorem
-- upgrades `Kernel.bernoulliProduct n` to a Markov kernel; then `μ ⊗ₘ κ` is a probability measure.
instance isProbabilityMeasure_uniformBernoulliProductJoint (n : ℕ) :
    IsProbabilityMeasure (uniformBernoulliProductJoint n) := by
  simpa [uniformBernoulliProductJoint] using
    (inferInstance : IsProbabilityMeasure ((volume : Measure ↑I) ⊗ₘ Kernel.bernoulliProduct n))

/-- The second marginal of the joint law is the mixture of the Bernoulli product kernel against
the uniform parameter measure. -/
-- Proof sketch: This is the standard `snd_compProd` identity for composition-products of a measure
-- and a kernel, applied to the concrete joint measure of the uniform Bernoulli family.
theorem snd_uniformBernoulliProductJoint (n : ℕ) :
    (uniformBernoulliProductJoint n).snd = Kernel.bernoulliProduct n ∘ₘ (volume : Measure ↑I) := by
  change (((volume : Measure ↑I) ⊗ₘ Kernel.bernoulliProduct n).snd =
    Kernel.bernoulliProduct n ∘ₘ (volume : Measure ↑I))
  exact Measure.snd_compProd (volume : Measure ↑I) (Kernel.bernoulliProduct n)

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable (n : ℕ) (P : Measure Ω) {X : Ω → ↑I} {Y : Ω → Fin n → Bool}

/-- If `X` is uniformly distributed on `[0,1]` and, for `P.map X`-almost every `x`, the
regular conditional law of the Boolean vector `Y` given `X = x` has jointly independent
coordinates with Bernoulli marginals of parameter `x`, then the conditional kernel agrees with
`Kernel.bernoulliProduct n` almost everywhere for volume on the unit interval. -/
theorem condDistrib_ae_eq_bernoulliProduct
    (hX_law : HasLaw X volume P) :
    -- Local instance justification (defeq pin): HasLaw X volume P supplies IsFiniteMeasure P for condDistrib in the dependent proposition.
    letI : IsProbabilityMeasure P := hX_law.isProbabilityMeasure
    ∀ (hcond_indep : Kernel.iIndepFun Function.eval (condDistrib Y X P) (P.map X))
      (hcond_marg :
        ∀ i : Fin n,
          (condDistrib Y X P).map (Function.eval i) =ᵐ[P.map X]
            fun x ↦ bernoulliMeasure true false x),
      condDistrib Y X P =ᵐ[volume] Kernel.bernoulliProduct n := by
  -- Local instance justification (defeq pin): HasLaw X volume P supplies the same IsFiniteMeasure P when the proof re-elaborates condDistrib.
  letI : IsProbabilityMeasure P := hX_law.isProbabilityMeasure
  intro hcond_indep hcond_marg
  classical
  let κ : Kernel ↑I (Fin n → Bool) := condDistrib Y X P
  have hκ_map :
      κ =ᵐ[P.map X] Kernel.bernoulliProduct n := by
    have hsingleton :
        ∀ᵐ x ∂P.map X,
          ∀ y : Fin n → Bool,
            κ x ({y} : Set (Fin n → Bool)) =
              (Kernel.bernoulliProduct n x) ({y} : Set (Fin n → Bool)) := by
      refine ae_all_iff.2 fun y : Fin n → Bool ↦ ?_
      have hfactor :
          ∀ᵐ x ∂P.map X,
            κ x ({y} : Set (Fin n → Bool)) =
              ∏ i : Fin n, (κ.map (Function.eval i) x) ({y i} : Set Bool) := by
        -- Specialize conditional independence to the singleton cylinder cutting out the word `y`.
        have hcond_formula :=
          (Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul
            (m := fun _ : Fin n ↦ inferInstance) (f := Function.eval)).1 hcond_indep
        have hraw :=
          hcond_formula (Finset.univ : Finset (Fin n)) (sets := fun i ↦ ({y i} : Set Bool))
            (fun i _ ↦ measurableSet_singleton (y i))
        filter_upwards [hraw] with x hx
        have hinter :
            (⋂ i ∈ (Finset.univ : Finset (Fin n)),
                Function.eval i ⁻¹' ({y i} : Set Bool)) =
              ({y} : Set (Fin n → Bool)) := by
          ext z
          simp [funext_iff]
        have hprod :
            (∏ i ∈ (Finset.univ : Finset (Fin n)),
                κ x (Function.eval i ⁻¹' ({y i} : Set Bool))) =
              ∏ i : Fin n, (κ.map (Function.eval i) x) ({y i} : Set Bool) := by
          rw [show
            (∏ i ∈ (Finset.univ : Finset (Fin n)),
                κ x (Function.eval i ⁻¹' ({y i} : Set Bool))) =
              ∏ i : Fin n, κ x (Function.eval i ⁻¹' ({y i} : Set Bool)) by
            rfl]
          refine Finset.prod_congr rfl ?_
          intro i hi
          symm
          exact Kernel.map_apply' κ (by fun_prop) x (measurableSet_singleton (y i))
        rw [hinter, hprod] at hx
        exact hx
      have hmarg :
          ∀ᵐ x ∂P.map X,
            ∀ i : Fin n,
              (κ.map (Function.eval i) x) ({y i} : Set Bool) =
                bernoulliMeasure true false x ({y i} : Set Bool) := by
        refine ae_all_iff.2 fun i ↦ ?_
        exact (hcond_marg i).mono fun x hx ↦
          congrArg (fun μ : Measure Bool ↦ μ ({y i} : Set Bool)) hx
      -- Rewrite the singleton mass using the coordinate marginals and identify it with the
      -- Bernoulli product mass at `y`.
      filter_upwards [hfactor, hmarg] with x hx_factor hx_marg
      have hprod :
          (∏ i : Fin n, (κ.map (Function.eval i) x) ({y i} : Set Bool)) =
            ∏ i : Fin n,
              bernoulliMeasure true false x ({y i} : Set Bool) := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        exact hx_marg i
      have hcoin :
          (Kernel.bernoulliProduct n x) ({y} : Set (Fin n → Bool)) =
            ∏ i : Fin n,
              bernoulliMeasure true false x ({y i} : Set Bool) := by
        rw [Kernel.bernoulliProduct_apply, Measure.pi_singleton]
      calc
        κ x ({y} : Set (Fin n → Bool)) =
            ∏ i : Fin n, (κ.map (Function.eval i) x) ({y i} : Set Bool) := hx_factor
        _ =
            ∏ i : Fin n,
              bernoulliMeasure true false x ({y i} : Set Bool) := hprod
        _ = (Kernel.bernoulliProduct n x) ({y} : Set (Fin n → Bool)) := hcoin.symm
    filter_upwards [hsingleton] with x hx
    -- On the finite codomain `Fin n → Bool`, equality of all singleton masses determines the
    -- entire conditional fiber measure.
    exact Measure.ext_of_singleton (μ := κ x) (ν := Kernel.bernoulliProduct n x) (fun y ↦ hx y)
  -- Transport the almost-everywhere equality from `P.map X` to `volume` using the law of `X`.
  simpa [κ, hX_law.map_eq] using hκ_map

/-- If `X` has the uniform law on the unit interval and the coordinates of `Y` are jointly
conditionally independent under `P.map X` with Bernoulli marginals of parameter `x`, then for
volume-almost every `x` the conditional law of `Y` given `X = x` is the Bernoulli product
measure `Kernel.bernoulliProduct n x` on `Fin n → Bool`. -/
theorem condDistrib_ae_eq_bernoulliProduct_apply
    (hX_law : HasLaw X volume P) :
    -- Local instance justification (defeq pin): HasLaw X volume P supplies IsFiniteMeasure P for condDistrib in the dependent proposition.
    letI : IsProbabilityMeasure P := hX_law.isProbabilityMeasure
    ∀ (hcond_indep : Kernel.iIndepFun Function.eval (condDistrib Y X P) (P.map X))
      (hcond_marg :
        ∀ i : Fin n,
          (condDistrib Y X P).map (Function.eval i) =ᵐ[P.map X]
            fun x ↦ bernoulliMeasure true false x),
      ∀ᵐ x ∂volume, condDistrib Y X P x = Kernel.bernoulliProduct n x := by
  intro hcond_indep hcond_marg
  exact condDistrib_ae_eq_bernoulliProduct n P hX_law hcond_indep hcond_marg

end

end ProbabilityTheory
