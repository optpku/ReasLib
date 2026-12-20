/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MapWithInput
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A signed Bernoulli kernel

The kernel chooses `1` or `-1` by comparing a uniform draw on the unit interval
with `(x + 1) / 2` clipped to that interval. Its mean equals `x` on `[-1, 1]`.
For an almost surely bounded observable with values in that interval, this gives
a signed kernel with the prescribed mean and a signed variable on a product
extension whose conditional expectation recovers the observable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory
namespace Kernel

/-- The weight obtained by clipping `(x + 1) / 2` to the unit interval. -/
@[expose] noncomputable def signedBernoulliThreshold (x : ℝ) : I :=
  ⟨max 0 (min 1 ((x + 1) / 2)), by
    constructor
    · exact le_max_left _ _
    · exact max_le (show (0 : ℝ) ≤ 1 by norm_num) (min_le_left _ _)⟩

/-- The signed Bernoulli sampler returns `1` when the unit-interval coordinate is at most
the clipped weight, and `-1` otherwise. -/
@[expose] noncomputable def signedBernoulliSample (z : ℝ × I) : ℝ :=
  if z.2 ≤ signedBernoulliThreshold z.1 then 1 else -1

/-- The clipping map is measurable. -/
lemma measurable_signedBernoulliThreshold : Measurable signedBernoulliThreshold := by
  let f : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x + 1) / 2))
  have hf : Measurable f := by
    fun_prop
  have hmem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    dsimp [f]
    constructor
    · exact le_max_left _ _
    · exact max_le (show (0 : ℝ) ≤ 1 by norm_num) (min_le_left _ _)
  change Measurable (fun x ↦ (⟨f x, hmem x⟩ : I))
  exact hf.subtype_mk

/-- The signed Bernoulli kernel obtained by pushing independent uniform unit-interval noise
through the signed sampler. Its mean is `x` for `x ∈ [-1, 1]`. -/
@[expose] noncomputable def signedBernoulli : Kernel ℝ ℝ :=
  mapWithInput (Kernel.const ℝ (volume : Measure I))
    (fun x u ↦ signedBernoulliSample (x, u))

/-- `signedBernoulliSample` is jointly measurable. -/
lemma measurable_signedBernoulliSample : Measurable signedBernoulliSample := by
  -- The sampler is piecewise constant on the measurable comparison event.
  refine measurable_const.piecewise ?_ measurable_const
  refine measurableSet_le (measurable_subtype_coe.comp measurable_snd) ?_
  exact (measurable_signedBernoulliThreshold.subtype_val).comp measurable_fst

/-- The explicit two-point kernel is Markov. -/
instance instIsMarkovKernelSignedBernoulli : IsMarkovKernel signedBernoulli := by
  unfold signedBernoulli mapWithInput
  exact Kernel.IsMarkovKernel.map _ measurable_signedBernoulliSample

/-- On each fiber `x`, the kernel is the pushforward of uniform
measure on `I` by `u ↦ signedBernoulliSample (x, u)`. -/
lemma signedBernoulli_apply (x : ℝ) :
    signedBernoulli x = (volume : Measure I).map (fun u : I ↦ signedBernoulliSample (x, u)) := by
  have hsample : Measurable (Function.uncurry (fun x u ↦ signedBernoulliSample (x, u))) :=
    measurable_signedBernoulliSample
  rw [signedBernoulli, mapWithInput_apply _ hsample, Kernel.const_apply]

/-- For a finite input measure `ν`, the joint law of the input and the signed sample under
the product with uniform unit-interval measure is `ν ⊗ₘ signedBernoulli`. -/
lemma map_signedBernoulliSample_eq_compProd (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (ν.prod (volume : Measure I)).map (fun z : ℝ × I ↦ (z.1, signedBernoulliSample z)) =
      ν ⊗ₘ signedBernoulli := by
  -- Compare both sides on measurable rectangles and identify each fiber with
  -- the defining pushforward measure of `signedBernoulli`.
  refine Measure.ext_prod ?_
  intro s t hs ht
  have hF_meas : Measurable (fun z : ℝ × I ↦ (z.1, signedBernoulliSample z)) := by
    exact measurable_fst.prodMk measurable_signedBernoulliSample
  rw [Measure.map_apply hF_meas (hs.prod ht), Measure.compProd_apply_prod hs ht]
  rw [Measure.prod_apply (hF_meas (hs.prod ht))]
  have hslice :
      (fun x : ℝ ↦
        (volume : Measure I)
          (Prod.mk x ⁻¹' ((fun z : ℝ × I ↦ (z.1, signedBernoulliSample z)) ⁻¹' (s ×ˢ t)))) =
        s.indicator (fun x ↦ signedBernoulli x t) := by
    funext x
    by_cases hx : x ∈ s
    · have hpre :
          Prod.mk x ⁻¹' ((fun z : ℝ × I ↦ (z.1, signedBernoulliSample z)) ⁻¹' (s ×ˢ t)) =
            (fun u : I ↦ signedBernoulliSample (x, u)) ⁻¹' t := by
        ext u
        simp [hx]
      rw [hpre, Set.indicator_of_mem hx, signedBernoulli_apply]
      rw [Measure.map_apply (μ := (volume : Measure I)) (f := fun u : I ↦ signedBernoulliSample (x, u))
        (measurable_signedBernoulliSample.comp measurable_prodMk_left) ht]
    · have hpre :
          Prod.mk x ⁻¹' ((fun z : ℝ × I ↦ (z.1, signedBernoulliSample z)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext u
        simp [hx]
      simp [hpre, Set.indicator, hx]
  rw [hslice, lintegral_indicator hs]

/-- The kernel is supported on `{-1,1}` for every parameter. -/
lemma signedBernoulli_apply_endpoints (x : ℝ) :
    signedBernoulli x (({-1} : Set ℝ) ∪ {1}) = 1 := by
  -- The sampler only outputs the two endpoint values, so the pushforward mass of that set is `1`.
  rw [signedBernoulli_apply x]
  have hs : MeasurableSet ((({-1} : Set ℝ) ∪ {1}) : Set ℝ) :=
    measurableSet_singleton (-1) |>.union (measurableSet_singleton 1)
  have hpre :
      (fun u : I ↦ signedBernoulliSample (x, u)) ⁻¹' ((({-1} : Set ℝ) ∪ {1}) : Set ℝ) = Set.univ := by
    ext u
    by_cases hu : u ≤ signedBernoulliThreshold x
    · simp [signedBernoulliSample, hu]
    · simp [signedBernoulliSample, hu]
  have hmap :=
    Measure.map_apply (μ := (volume : Measure I)) (f := fun u : I ↦ signedBernoulliSample (x, u))
      (measurable_signedBernoulliSample.comp measurable_prodMk_left) hs
  rw [hmap, hpre, measure_univ]

/-- On `[-1,1]`, the clipping map is inactive. -/
lemma coe_signedBernoulliThreshold_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    ((signedBernoulliThreshold x : I) : ℝ) = (x + 1) / 2 := by
  have hx' := abs_le.mp hx
  have hx_left : -1 ≤ x := hx'.1
  have hx_right : x ≤ 1 := hx'.2
  have hnonneg : 0 ≤ (x + 1) / 2 := by linarith
  have hone : (x + 1) / 2 ≤ 1 := by linarith
  simp [signedBernoulliThreshold, hnonneg, hone]

/-- The kernel mean is `2 * signedBernoulliThreshold x - 1`. -/
lemma integral_signedBernoulli (x : ℝ) :
    ∫ y, y ∂signedBernoulli x = 2 * ((signedBernoulliThreshold x : I) : ℝ) - 1 := by
  let q : I := signedBernoulliThreshold x
  have hrepr :
      (fun u : I ↦ signedBernoulliSample (x, u)) =
        fun u : I ↦ 2 * Set.indicator (Set.Iic q) (fun _ : I ↦ (1 : ℝ)) u - 1 := by
    funext u
    by_cases hu : u ≤ q
    · simp [signedBernoulliSample, hu, Set.indicator, q]
      norm_num
    · simp [signedBernoulliSample, hu, Set.indicator, q]
  have hIic : MeasurableSet (Set.Iic q : Set I) := measurableSet_Iic
  have hmap :
      ∫ y, y ∂((volume : Measure I).map (fun u : I ↦ signedBernoulliSample (x, u))) =
        ∫ u, signedBernoulliSample (x, u) ∂(volume : Measure I) := by
    simpa using
      (integral_map_of_stronglyMeasurable (μ := (volume : Measure I))
        (φ := fun u : I ↦ signedBernoulliSample (x, u)) (f := fun y : ℝ ↦ y)
        (measurable_signedBernoulliSample.comp measurable_prodMk_left)
        stronglyMeasurable_id)
  rw [signedBernoulli_apply x]
  rw [hmap, hrepr]
  have hconst : Integrable (fun _ : I ↦ (1 : ℝ)) (volume : Measure I) := integrable_const 1
  rw [integral_sub ((hconst.indicator hIic).const_mul 2) hconst]
  rw [integral_const_mul, integral_indicator hIic, integral_const, smul_eq_mul, integral_const]
  have hvol : (volume : Measure I).real (Set.Iic q) = (q : ℝ) := by
    rw [Measure.real, unitInterval.volume_Iic]
    exact ENNReal.toReal_ofReal q.2.1
  simp [hvol, q, two_mul, sub_eq_add_neg]

/-- On `[-1,1]`, the kernel mean is exactly `x`. -/
lemma integral_signedBernoulli_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    ∫ y, y ∂signedBernoulli x = x := by
  -- Once the clipping is inactive, the mean simplifies to the affine identity
  -- `2 * ((x + 1)/2) - 1`.
  rw [integral_signedBernoulli, coe_signedBernoulliThreshold_of_abs_le_one hx]
  ring

end Kernel

universe u

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `X` is measurable and `|X| ≤ 1` almost surely, there is a Markov kernel with mass one
on `{-1, 1}` and mean `x` for `μ.map X`-almost every `x`. -/
theorem exists_signed_kernel_with_mean_of_abs_le_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ 1) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      (∀ᵐ x ∂(μ.map X), κ x (({-1} : Set ℝ) ∪ {1}) = (1 : ENNReal)) ∧
      (fun x ↦ ∫ y, y ∂κ x) =ᵐ[μ.map X] fun x ↦ x := by
  refine ⟨Kernel.signedBernoulli, inferInstance, ?_, ?_⟩
  · -- The explicit kernel is supported on `{-1,1}` for every parameter, hence certainly a.e.
    exact Filter.Eventually.of_forall Kernel.signedBernoulli_apply_endpoints
  · -- The mean identity holds on `μ.map X`-almost every `x` because those
    -- `x` still lie in `[-1,1]`.
    have habs_meas : MeasurableSet {x : ℝ | |x| ≤ 1} := by
      exact measurableSet_le continuous_abs.measurable measurable_const
    have hX_bdd_map : ∀ᵐ x ∂(μ.map X), |x| ≤ 1 := by
      rw [ae_map_iff hX_meas.aemeasurable habs_meas]
      simpa using hX_bdd
    filter_upwards [hX_bdd_map] with x hx
    exact Kernel.integral_signedBernoulli_of_abs_le_one hx

/-- For measurable `X` with `|X| ≤ 1` almost surely, the uniform product extension admits a
measurable variable with range in `{-1, 1}` whose conditional expectation given
`X ∘ Prod.fst` equals `X ∘ Prod.fst` almost surely. -/
theorem exists_signed_condExp_eq_of_abs_le_one_prod [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ 1) :
    ∃ Y : Ω × I → ℝ, Measurable Y ∧ Set.range Y ⊆ ({-1, 1} : Set ℝ) ∧
      (μ.prod (volume : Measure I))[Y |
          MeasurableSpace.comap (X ∘ Prod.fst) (borel ℝ)] =ᵐ[μ.prod (volume : Measure I)]
        X ∘ Prod.fst :=
by
  let ρ : Measure (Ω × I) := μ.prod (volume : Measure I)
  let Y : Ω × I → ℝ := fun p ↦ Kernel.signedBernoulliSample (X p.1, p.2)
  refine ⟨Y, ?_, ?_, ?_⟩
  · -- The product-extension sampler is measurable because it is the explicit sampler composed with
    -- `(ω, u) ↦ (X ω, u)`.
    exact Kernel.measurable_signedBernoulliSample.comp
      ((hX_meas.comp measurable_fst).prodMk measurable_snd)
  · -- The sampler only returns the values `-1` and `1`.
    intro y hy
    rcases hy with ⟨p, rfl⟩
    by_cases hp : p.2 ≤ Kernel.signedBernoulliThreshold (X p.1)
    · simp [Y, Kernel.signedBernoulliSample, hp]
    · simp [Y, Kernel.signedBernoulliSample, hp]
  · have hY_meas : Measurable Y := by
      exact Kernel.measurable_signedBernoulliSample.comp
        ((hX_meas.comp measurable_fst).prodMk measurable_snd)
    have hXfst_meas : Measurable (X ∘ (Prod.fst : Ω × I → Ω)) := hX_meas.comp measurable_fst
    have hmapX :
        ρ.map (X ∘ Prod.fst) = μ.map X := by
      -- The auxiliary unit-interval coordinate is independent noise, so forgetting it recovers `μ`.
      calc
        ρ.map (X ∘ Prod.fst) = (ρ.map (Prod.fst : Ω × I → Ω)).map X := by
          simpa [Function.comp_def] using
            (Measure.map_map (μ := ρ) (f := (Prod.fst : Ω × I → Ω)) (g := X)
              hX_meas measurable_fst).symm
        _ = μ.map X := by
          simp [ρ]
    have hY_norm_le : ∀ p : Ω × I, ‖Y p‖ ≤ 1 := by
      intro p
      by_cases hp : p.2 ≤ Kernel.signedBernoulliThreshold (X p.1)
      · simp [Y, Kernel.signedBernoulliSample, hp]
      · simp [Y, Kernel.signedBernoulliSample, hp]
    have hY_int : Integrable Y ρ :=
      Integrable.of_bound hY_meas.aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall hY_norm_le
    have hpair :
        ρ.map (fun p ↦ ((X ∘ Prod.fst) p, Y p)) =
          ρ.map (X ∘ Prod.fst) ⊗ₘ Kernel.signedBernoulli := by
      have hmapProd :
          ρ.map (Prod.map X (fun u : I ↦ u)) = (μ.map X).prod (volume : Measure I) := by
        simpa [ρ] using
          (Measure.map_prod_map (μa := μ) (μc := (volume : Measure I))
            (f := X) (g := fun u : I ↦ u) hX_meas measurable_id).symm
      -- First push `(ω, u)` to `(X ω, u)`, then apply the already identified pair law on `ℝ × I`.
      calc
        ρ.map (fun p ↦ ((X ∘ Prod.fst) p, Y p)) =
            ρ.map (((fun z : ℝ × I ↦ (z.1, Kernel.signedBernoulliSample z)) ∘ Prod.map X (fun u : I ↦ u))) := by
          rfl
        _ = (ρ.map (Prod.map X (fun u : I ↦ u))).map (fun z : ℝ × I ↦ (z.1, Kernel.signedBernoulliSample z)) := by
          symm
          exact AEMeasurable.map_map_of_aemeasurable
            ((measurable_fst.prodMk Kernel.measurable_signedBernoulliSample).aemeasurable)
            ((hX_meas.prodMap measurable_id).aemeasurable)
        _ = ((μ.map X).prod (volume : Measure I)).map
            (fun z : ℝ × I ↦ (z.1, Kernel.signedBernoulliSample z)) := by
          rw [hmapProd]
        _ = (μ.map X) ⊗ₘ Kernel.signedBernoulli := Kernel.map_signedBernoulliSample_eq_compProd (μ.map X)
        _ = ρ.map (X ∘ Prod.fst) ⊗ₘ Kernel.signedBernoulli := by
          rw [hmapX]
    have hcond :
        condDistrib Y (X ∘ Prod.fst) ρ =ᵐ[ρ.map (X ∘ Prod.fst)] Kernel.signedBernoulli :=
      condDistrib_ae_eq_of_measure_eq_compProd hXfst_meas.aemeasurable hY_meas.aemeasurable hpair
    have hX_bdd_map : ∀ᵐ x ∂ρ.map (X ∘ Prod.fst), |x| ≤ 1 := by
      rw [hmapX]
      have habs_meas : MeasurableSet {x : ℝ | |x| ≤ 1} := by
        exact measurableSet_le continuous_abs.measurable measurable_const
      rw [ae_map_iff hX_meas.aemeasurable habs_meas]
      simpa using hX_bdd
    have hmean_map :
        (fun x ↦ ∫ y, y ∂condDistrib Y (X ∘ Prod.fst) ρ x) =ᵐ[ρ.map (X ∘ Prod.fst)] fun x ↦ x := by
      -- After identifying the joint law, work on the pushed-forward law of
      -- `X ∘ Prod.fst` instead of transporting kernels back through the product space.
      filter_upwards [hcond, hX_bdd_map] with x hxcond hxbdd
      rw [hxcond]
      exact Kernel.integral_signedBernoulli_of_abs_le_one hxbdd
    have hmean :
        (fun p ↦ ∫ y, y ∂condDistrib Y (X ∘ Prod.fst) ρ ((X ∘ Prod.fst) p)) =ᵐ[ρ]
          X ∘ Prod.fst :=
      ae_eq_comp hXfst_meas.aemeasurable hmean_map
    -- The conditional expectation is the mean of the conditional law, and that mean is exactly
    -- `X ∘ Prod.fst`.
    calc
      ρ[Y | MeasurableSpace.comap (X ∘ Prod.fst) (borel ℝ)] =ᵐ[ρ]
          fun p ↦ ∫ y, y ∂condDistrib Y (X ∘ Prod.fst) ρ ((X ∘ Prod.fst) p) := by
        rw [← BorelSpace.measurable_eq (α := ℝ)]
        exact condExp_ae_eq_integral_condDistrib' hXfst_meas hY_int
      _ =ᵐ[ρ] X ∘ Prod.fst := hmean

end ProbabilityTheory
