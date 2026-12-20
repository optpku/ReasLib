/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.GEM
public import ReasLib.Probability.Distributions.Dirichlet.SizeBiased
public import ReasLib.MeasureTheory.Measure.Measurability
import ReasLib.Probability.Distributions.Beta
import ReasLib.Probability.Moments.Determinacy
import ReasLib.Probability.Moments.FrechetShohat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The GEM limit of size-biased Dirichlet laws

As the dimension grows, the padded beta inputs for the size-biased
symmetric Dirichlet construction converge weakly on sequence space to
the product of independent `Beta(1, θ)` laws for `θ > 0`. The continuous
stick-breaking map then gives weak convergence of the corresponding
size-biased Dirichlet sequences to the `GEM(0, θ)` law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- On a finite window below `n`, restricting the fixed-space
embedding is just the corresponding `piCongrLeft` reindexing of the selected `Fin n`
coordinates. -/
private theorem restrict_padStickBreakingInput_eq_piCongrLeft_comp
    {n : ℕ} (I : Finset ℕ) (hI : ∀ i : I, (i : ℕ) < n) :
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
    es ∘ (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩) =
      fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v) := by
  classical
  let e : Fin I.card ≃ I :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
  let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
  have hcomp :
      es ∘ (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩) =
        fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v) := by
    funext v
    ext i
    -- `piCongrLeft` only reindexes the same finite tuple of embedded coordinates.
    have hcoord :
        es (fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩) i =
          (fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩) (e.symm i) := by
      simpa [es] using!
        (Equiv.piCongrLeft_apply_apply
          (fun _ : I ↦ ℝ)
          e
          (fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩)
          (e.symm i))
    -- On the chosen window every embedded coordinate uses the `< n` branch.
    have hi : ((i : I) : ℕ) < n := hI i
    simpa [Finset.restrict, padStickBreakingInput_apply_lt (v := v) hi] using
      hcoord
  simpa [e, es] using hcomp

/-- After restricting to a finite window below `n`, the embedded input
law is the `piCongrLeft` image of the selected finite coordinate tuple from the original
`Fin n`-indexed Beta product law. -/
private theorem map_restrict_paddedInput_eq_piCongrLeft_map
    (θ : ℝ) {n : ℕ} (I : Finset ℕ) (hI : ∀ i : I, (i : ℕ) < n) :
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
    Measure.map (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v))
      (finiteSizeBiasedDirichletInputMeasure θ n) =
      Measure.map es
        (Measure.map
          (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩)
          (finiteSizeBiasedDirichletInputMeasure θ n)) := by
  classical
  let e : Fin I.card ≃ I :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
  let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
  have htupleMeas :
      Measurable (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩) := by
    rw [measurable_pi_iff]
    intro j
    simpa using (measurable_pi_apply (⟨((e j : I) : ℕ), hI (e j)⟩ : Fin n))
  have hmap :
      Measure.map
          (fun v : Fin n → ℝ ↦ es (fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩))
          (finiteSizeBiasedDirichletInputMeasure θ n) =
        Measure.map es
          (Measure.map
            (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩)
            (finiteSizeBiasedDirichletInputMeasure θ n)) := by
    -- This is the standard `Measure.map_map` factorization through the
    -- coordinate-selection tuple.
    simpa [Function.comp] using! (Measure.map_map es.measurable htupleMeas).symm
  -- Replace the restricted embedding by the transported tuple map, then apply the
  -- generic pushforward factorization through `Measure.map_map`.
  calc
    Measure.map (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v))
        (finiteSizeBiasedDirichletInputMeasure θ n) =
      Measure.map
        (fun v : Fin n → ℝ ↦ es (fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩))
        (finiteSizeBiasedDirichletInputMeasure θ n) := by
          congr 1
          funext v
          simpa [Function.comp, e, es] using
          (congrFun (restrict_padStickBreakingInput_eq_piCongrLeft_comp (n := n) I hI) v).symm
    _ = Measure.map es
          (Measure.map
            (fun v : Fin n → ℝ ↦ fun j : Fin I.card ↦ v ⟨((e j : I) : ℕ), hI (e j)⟩)
            (finiteSizeBiasedDirichletInputMeasure θ n)) := hmap

/-- Once a finite window lies below `n`, the restricted embedded input
law is exactly the finite product of the selected Beta marginals. -/
private theorem map_restrict_paddedInput_eq_pi
    (θ : ℝ) (hθ : 0 < θ) {n : ℕ} (I : Finset ℕ) (hI : ∀ i : I, (i : ℕ) < n) :
    Measure.map (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v))
      (finiteSizeBiasedDirichletInputMeasure θ n) =
      Measure.pi (fun i : I ↦
        betaMeasure (1 + θ / (n + 1 : ℝ))
          (θ * ((n - ((i : I) : ℕ) : ℝ) / (n + 1 : ℝ)))) := by
  classical
  let μ : Fin n → ProbabilityMeasure ℝ := fun i ↦
    ⟨betaMeasure (1 + θ / (n + 1 : ℝ))
      (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ))), by
      have hi : 0 < (n - i.1 : ℝ) := by
        have hi' : (i.1 : ℝ) < n := by
          exact_mod_cast i.2
        linarith
      have hleft : 0 < 1 + θ / (n + 1 : ℝ) := by
        positivity
      have hright : 0 < θ * ((n - i.1 : ℝ) / (n + 1 : ℝ)) := by
        positivity
      exact isProbabilityMeasureBeta hleft hright⟩
  let g : I → Fin n := fun i ↦ ⟨((i : I) : ℕ), hI i⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    exact congrArg Fin.val hij
  have hrestrict :
      (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v)) =
        fun v : Fin n → ℝ ↦ fun i : I => v (g i) := by
    funext v
    ext i
    -- On a window below `n`, the restriction only reads the `< n` branch of the
    -- fixed-space embedding, so it is just coordinate evaluation at the selected index.
    simpa [Finset.restrict, g] using
      (padStickBreakingInput_apply_lt (v := v) (hk := hI i))
  have hbase :
      iIndepFun (fun j : Fin n ↦ fun v : Fin n → ℝ ↦ v j) (Measure.pi (fun j ↦ (μ j : Measure ℝ))) := by
    -- The canonical coordinate projections are independent under a product law.
    simpa using
      (iIndepFun_pi (μ := fun j ↦ (μ j : Measure ℝ)) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
  have hselected :
      iIndepFun (fun i : I ↦ fun v : Fin n → ℝ ↦ v (g i)) (Measure.pi (fun j ↦ (μ j : Measure ℝ))) :=
    hbase.precomp hg_inj
  have hmap :
      (Measure.pi (fun j ↦ (μ j : Measure ℝ))).map (fun v : Fin n → ℝ ↦ fun i : I => v (g i)) =
        Measure.pi (fun i : I ↦ (Measure.pi (fun j ↦ (μ j : Measure ℝ))).map (fun v : Fin n → ℝ ↦ v (g i))) := by
    -- Finite independence upgrades the joint selected-coordinate law to the
    -- product of its one-dimensional marginals.
    exact (iIndepFun_iff_map_fun_eq_pi_map
      (μ := Measure.pi (fun j ↦ (μ j : Measure ℝ)))
      (f := fun i : I ↦ fun v : Fin n → ℝ ↦ v (g i))
      (fun i ↦ (measurable_pi_apply (g i)).aemeasurable)).1 hselected
  have hcoord :
      ∀ i : I, (Measure.pi (fun j ↦ (μ j : Measure ℝ))).map (fun v : Fin n → ℝ ↦ v (g i)) = (μ (g i) : Measure ℝ) := by
    intro i
    -- Each selected coordinate marginal is the corresponding Beta factor.
    simpa [g] using (measurePreserving_eval (fun j ↦ (μ j : Measure ℝ)) (g i)).map_eq
  change Measure.map (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v))
      (Measure.pi (fun j ↦ (μ j : Measure ℝ))) =
    Measure.pi (fun i : I ↦
      betaMeasure (1 + θ / (n + 1 : ℝ))
        (θ * ((n - ((i : I) : ℕ) : ℝ) / (n + 1 : ℝ))))
  calc
    Measure.map (fun v : Fin n → ℝ ↦ I.restrict (padStickBreakingInput n v))
        (Measure.pi (fun j ↦ (μ j : Measure ℝ))) =
      (Measure.pi (fun j ↦ (μ j : Measure ℝ))).map (fun v : Fin n → ℝ ↦ fun i : I => v (g i)) := by
        simpa [hrestrict]
    _ = Measure.pi (fun i : I ↦ (Measure.pi (fun j ↦ (μ j : Measure ℝ))).map (fun v : Fin n → ℝ ↦ v (g i))) := hmap
    _ = Measure.pi (fun i : I ↦ (μ (g i) : Measure ℝ)) := by
        congr 1
        funext i
        exact hcoord i
    _ = Measure.pi (fun i : I ↦
          betaMeasure (1 + θ / (n + 1 : ℝ))
            (θ * ((n - ((i : I) : ℕ) : ℝ) / (n + 1 : ℝ)))) := by
        rfl

/-- Every embedded finite input law is carried by the compact unit cube
in `ℕ → ℝ`. -/
private theorem map_paddedDirichletInput_compl_unitCube
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    Measure.map (padStickBreakingInput n)
        (finiteSizeBiasedDirichletInputMeasure θ n)
      (Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
  let μ : Fin n → ProbabilityMeasure ℝ := fun i ↦
    ⟨betaMeasure (1 + θ / (n + 1 : ℝ))
      (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ))), by
      have hi : 0 < (n - i.1 : ℝ) := by
        have hi' : (i.1 : ℝ) < n := by
          exact_mod_cast i.2
        linarith
      have hleft : 0 < 1 + θ / (n + 1 : ℝ) := by
        positivity
      have hright : 0 < θ * ((n - i.1 : ℝ) / (n + 1 : ℝ)) := by
        positivity
      exact isProbabilityMeasureBeta hleft hright⟩
  let KFin : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  let KNat : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1)
  have hcoord : ∀ i : Fin n, Set.univ ≤ᶠ[ae (μ i : Measure ℝ)] Set.Icc (0 : ℝ) 1 := by
    intro i
    have hmem : ∀ᵐ x ∂(μ i : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [μ] using
        (ae_mem_Icc_betaMeasure
          (1 + θ / (n + 1 : ℝ))
          (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ))))
    exact hmem.mono fun x hx _ => hx
  have hKFin :
      KFin ∈ ae (Measure.pi (fun j ↦ (μ j : Measure ℝ))) := by
    -- The finite Beta product law is almost surely inside the finite unit cube,
    -- because every coordinate Beta factor is supported on `[0,1]`.
    have hKFin' : Set.univ ≤ᶠ[ae (Measure.pi (fun j ↦ (μ j : Measure ℝ)))] KFin := by
      simpa [KFin] using
      (Measure.ae_le_set_pi (μ := fun j ↦ (μ j : Measure ℝ)) (I := Set.univ)
        (s := fun _ : Fin n ↦ Set.univ)
        (t := fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) fun i _ ↦ hcoord i
      )
    exact hKFin'.mono fun v hv => hv (by trivial)
  have hKNat_preimage :
      {v : Fin n → ℝ | padStickBreakingInput n v ∈ KNat} ∈ ae (Measure.pi (fun j ↦ (μ j : Measure ℝ))) := by
    -- Once all finite coordinates lie in `[0,1]`, the embedding preserves this
    -- support by keeping those coordinates, inserting `1`, and padding with `0`.
    filter_upwards [hKFin] with v hv
    exact padStickBreakingInput_mem_unitCube (v := v) fun i ↦ hv i (by simp)
  have hKNat :
      KNat ∈ ae (Measure.map (padStickBreakingInput n) (Measure.pi (fun j ↦ (μ j : Measure ℝ)))) := by
    -- Push the almost-sure unit-cube support through the measurable embedding map.
    exact (mem_ae_map_iff
      (measurable_padStickBreakingInput n).aemeasurable
      (MeasurableSet.univ_pi fun _ ↦ isClosed_Icc.measurableSet)).2 hKNat_preimage
  simpa [finiteSizeBiasedDirichletInputMeasure_def, μ, KNat, mem_ae_iff] using hKNat

/-- Positive-parameter Beta laws have finite absolute moments of every
order. -/
private theorem integrableAbsPow_id_betaMeasure_of_pos
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ (p : ℝ)) (betaMeasure a b) := by
  simpa only [Real.rpow_natCast] using integrable_abs_pow_betaMeasure ha hb p

/-- Positive-parameter Beta laws have an exponential `|x|`-moment on
`[0,1]`. -/
private theorem integrableExpAbs_id_betaMeasure_of_pos
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) (betaMeasure a b) := by
  let law : ProbabilityMeasure ℝ := ⟨betaMeasure a b, isProbabilityMeasureBeta ha hb⟩
  change Integrable _ (law : Measure ℝ)
  refine Integrable.of_bound ?_ (Real.exp t) ?_
  · fun_prop
  · filter_upwards [ae_mem_Icc_betaMeasure a b] with x hx
    have hxabs_le : |x| ≤ 1 := by
      simpa [abs_of_nonneg hx.1] using hx.2
    have hmul : t * |x| ≤ t * 1 := mul_le_mul_of_nonneg_left hxabs_le ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    simpa [mul_one] using Real.exp_le_exp.mpr hmul

/-- A bounded continuous version of `x ↦ x^p` that agrees with
`x ^ p` on `[0,1]`. -/
private def unitIntervalClampPow (p : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ (max 0 (min x 1)) ^ p)
    ((continuous_const.max (continuous_id.min continuous_const)).pow p)
    1
    (fun x ↦ by
      have hclamp_nonneg : 0 ≤ max (0 : ℝ) (min x 1) := le_max_left _ _
      have hclamp_le_one : max (0 : ℝ) (min x 1) ≤ 1 := by
        refine max_le ?_ (min_le_right _ _)
        norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · simpa using pow_le_one₀ hclamp_nonneg hclamp_le_one
      · positivity)

/-- The clamped power test equals the raw moment function on
`[0,1]`. -/
private theorem unitIntervalClampPow_apply_of_mem_Icc
    (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalClampPow p x = x ^ p := by
  -- On `[0,1]` the clamp collapses to the identity, so the bounded test becomes
  -- The ordinary power function.
  simp [unitIntervalClampPow, hx.1, hx.2, max_eq_right hx.1, min_eq_left hx.2]

/-- Every finite measure supported on `[0,1]` has finite absolute
natural moments. -/
private theorem integrableAbsNatPow_of_ae_mem_Icc
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (p : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  -- On `[0,1]`, the function `x ↦ |x| ^ p` is nonnegative and bounded by `1`,
  -- so finite measure already gives integrability.
  refine Integrable.of_bound ?_ 1 ?_
  · simpa using!
      ((continuous_abs.pow p).aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p) μ)
  · filter_upwards [hμ] with x hx
    have hxpow : x ^ p ≤ 1 := pow_le_one₀ hx.1 hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa [abs_of_nonneg hx.1] using hxpow
    · positivity

/-- On measures supported in `[0,1]`, the bounded clamped power test
computes the raw moment. -/
private theorem integral_unitIntervalClampPow_eq_moment_of_ae_mem_Icc
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (p : ℕ) :
    ∫ x, (unitIntervalClampPow p : ℝ → ℝ) x ∂μ = moment id p μ := by
  -- Under the support hypothesis, the bounded clamped test agrees almost
  -- everywhere with the raw moment integrand.
  rw [moment]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with x hx
  simpa [Function.comp, unitIntervalClampPow_apply_of_mem_Icc p hx]

/-- For a fixed selected coordinate, the shifted Beta tail ratio tends
to `1`. -/
private theorem shiftedSelectedBetaRatio_tendsto_one
    {k N : ℕ} (hkN : k < N) :
    Tendsto
      (fun m : ℕ ↦ (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))
      atTop
      (nhds 1) := by
  have hkNle : k ≤ N := Nat.le_of_lt hkN
  have hrewrite :
      (fun m : ℕ ↦ (((m + N) - k : ℝ) / (m + N + 1 : ℝ))) =
        fun m : ℕ ↦
          ((((N - k : ℕ) : ℝ) + 1 * m) / (((N + 1 : ℕ) : ℝ) + 1 * m)) := by
    funext m
    have hNk : (((N - k : ℕ) : ℝ)) = (N : ℝ) - k := by
      rw [Nat.cast_sub hkNle]
    calc
      (↑m + ↑N - ↑k) / (↑m + ↑N + 1)
          = (↑m + (((N - k : ℕ) : ℝ))) / (↑m + (((N + 1 : ℕ) : ℝ))) := by
              rw [hNk]
              have hden : (↑m + ↑N + 1 : ℝ) = ↑m + (((N + 1 : ℕ) : ℝ)) := by
                simp [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
              rw [hden]
              ring
      _ = ((((N - k : ℕ) : ℝ) + 1 * m) / (((N + 1 : ℕ) : ℝ) + 1 * m)) := by
              ring
  rw [hrewrite]
  -- Once the numerator and denominator are frozen in the same affine `m`-normal
  -- form, the standard quotient limit applies directly.
  simpa using
    (tendsto_add_mul_div_add_mul_atTop_nhds
      (((N - k : ℕ) : ℝ))
      (((N + 1 : ℕ) : ℝ))
      (1 : ℝ)
      (d := (1 : ℝ))
      one_ne_zero)

/-- The moments of the shifted selected Beta factor converge to the
moments of `Beta(1, θ)`. -/
private theorem tendsto_shiftedSelectedBetaMoment
    (θ : ℝ) (hθ : 0 < θ) {k N : ℕ} (hkN : k < N) (p : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        moment id p
          (betaMeasure
            (1 + θ / (m + N + 1 : ℝ))
            (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ))))
      )
      atTop
      (nhds (moment id p (betaMeasure 1 θ))) := by
  have hthetaDiv :
      Tendsto (fun m : ℕ ↦ θ / (m + N + 1 : ℝ)) atTop (nhds 0) := by
    -- The additive shift in the denominator does not affect the reciprocal limit.
    convert
      (tendsto_const_div_atTop_nhds_zero_nat θ).comp (tendsto_add_atTop_nat (N + 1)) using 1
    ext m
    simp [Nat.cast_add, add_assoc, add_left_comm, add_comm]
  have hratio :
      Tendsto
        (fun m : ℕ ↦ (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))
        atTop
        (nhds 1) :=
    shiftedSelectedBetaRatio_tendsto_one (k := k) (N := N) hkN
  have hmoment_expand :
      (fun m : ℕ ↦
        moment id p
          (betaMeasure
            (1 + θ / (m + N + 1 : ℝ))
            (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ))))) =
        fun m : ℕ ↦
          ∏ j ∈ Finset.range p,
            (1 + θ / (m + N + 1 : ℝ) + j) /
              (1 + θ / (m + N + 1 : ℝ) +
                θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) + j) := by
    funext m
    have hleft : 0 < 1 + θ / (m + N + 1 : ℝ) := by
      positivity
    have hnum : 0 < (((m + N) - k : ℕ) : ℝ) := by
      have hklt : k < m + N := by
        omega
      exact_mod_cast Nat.sub_pos_of_lt hklt
    have hright :
        0 < θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) := by
      have hden : 0 < (m + N + 1 : ℝ) := by
        positivity
      have hnum' : 0 < (m + N : ℝ) - k := by
        have hklt : (k : ℝ) < m + N := by
          exact_mod_cast (show k < m + N by omega)
        linarith
      exact mul_pos hθ (div_pos hnum' hden)
    -- Specialize the Beta moment product formula to the identity random variable
    -- Under the shifted Beta law.
    simpa [moment, add_assoc, add_left_comm, add_comm] using
      (beta_moment_formula
        (1 + θ / (m + N + 1 : ℝ))
        (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))
        hleft
        hright
        (ProbabilityTheory.HasLaw.id
          (μ := betaMeasure
            (1 + θ / (m + N + 1 : ℝ))
            (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))))
        p)
  have htarget :
      moment id p (betaMeasure 1 θ) =
        ∏ j ∈ Finset.range p, ((1 : ℝ) + j) / ((1 : ℝ) + θ + j) := by
    -- The limit moments are the textbook Beta moments at parameters `(1, θ)`.
    simpa [moment, add_assoc, add_left_comm, add_comm] using
      (beta_moment_formula
        (1 : ℝ)
        θ
        zero_lt_one
        hθ
        (ProbabilityTheory.HasLaw.id (μ := betaMeasure 1 θ))
        p)
  rw [hmoment_expand, htarget]
  refine tendsto_finsetProd _ ?_
  intro j hj
  have hnum :
      Tendsto
        (fun m : ℕ ↦ 1 + θ / (m + N + 1 : ℝ) + j)
        atTop
        (nhds ((1 : ℝ) + j)) := by
    -- The numerator tends to `1 + j` because the shifted `θ/(m+N+1)` term vanishes.
    simpa [add_assoc] using ((hthetaDiv.const_add (1 : ℝ)).add_const (j : ℝ))
  have hscaledRatio :
      Tendsto
        (fun m : ℕ ↦ θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))
        atTop
        (nhds (θ * 1)) := by
    -- Multiply the stabilized ratio limit by the fixed parameter `θ`.
    simpa using (tendsto_const_nhds.mul hratio)
  have hden :
      Tendsto
        (fun m : ℕ ↦
          1 + θ / (m + N + 1 : ℝ) +
            θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) + j)
        atTop
        (nhds ((1 : ℝ) + θ + j)) := by
    -- The denominator is the sum of the vanishing shift, the limiting `θ`, and
    -- The fixed offset `1 + j`.
    simpa [add_assoc, add_left_comm, add_comm] using
      (((hthetaDiv.const_add (1 : ℝ)).add hscaledRatio).add_const (j : ℝ))
  have hden_ne : ((1 : ℝ) + θ + j) ≠ 0 := by
    positivity
  exact hnum.div hden hden_ne

/-- The shifted selected Beta factor has total mass `1`. -/
private theorem isProbabilityMeasure_shiftedSelectedBetaFactor
    (θ : ℝ) (hθ : 0 < θ) (k N m : ℕ) (hkN : k < N) :
    IsProbabilityMeasure
      (betaMeasure
        (1 + θ / (m + N + 1 : ℝ))
        (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)))) := by
  -- The first parameter is always strictly positive, and the second one is
  -- positive because `k < N ≤ m + N`.
  have hleft : 0 < 1 + θ / (m + N + 1 : ℝ) := by
    positivity
  have hnum : 0 < (((m + N) - k : ℕ) : ℝ) := by
    have hklt : k < m + N := by
      omega
    exact_mod_cast Nat.sub_pos_of_lt hklt
  have hright : 0 < θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) := by
    have hden : 0 < (m + N + 1 : ℝ) := by
      positivity
    have hnum' : 0 < (m + N : ℝ) - k := by
      have hklt : (k : ℝ) < m + N := by
        exact_mod_cast (show k < m + N by omega)
      exact sub_pos.mpr hklt
    have hfrac : 0 < (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) := by
      exact div_pos hnum' hden
    positivity
  exact isProbabilityMeasureBeta hleft hright

/-- The shifted selected Beta factor packaged as a probability measure. -/
private noncomputable def shiftedSelectedBetaFactorProbabilityMeasure
    (θ : ℝ) (hθ : 0 < θ) (k N m : ℕ) (hkN : k < N) : ProbabilityMeasure ℝ :=
  ⟨betaMeasure
      (1 + θ / (m + N + 1 : ℝ))
      (θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ))),
    isProbabilityMeasure_shiftedSelectedBetaFactor θ hθ k N m hkN⟩

/-- The shifted selected Beta factor converges weakly to
`Beta(1, θ)`. -/
private theorem tendsto_shiftedSelectedBetaFactor
    (θ : ℝ) (hθ : 0 < θ) {k N : ℕ} (hkN : k < N) :
    Tendsto
      (fun m ↦ shiftedSelectedBetaFactorProbabilityMeasure θ hθ k N m hkN)
      atTop
      (nhds
        (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
          ProbabilityMeasure ℝ)) := by
  let ν : ℕ → ProbabilityMeasure ℝ :=
    fun m ↦ shiftedSelectedBetaFactorProbabilityMeasure θ hθ k N m hkN
  let μ : ProbabilityMeasure ℝ :=
    ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
  have hfinite :
      ∀ p : ℕ, ∀ᶠ m in atTop, Integrable (fun x : ℝ ↦ |x| ^ (p : ℝ)) (ν m : Measure ℝ) := by
    intro p
    refine Filter.Eventually.of_forall ?_
    intro m
    have hleft : 0 < 1 + θ / (m + N + 1 : ℝ) := by
      positivity
    have hnum : 0 < (((m + N) - k : ℕ) : ℝ) := by
      have hklt : k < m + N := by
        omega
      exact_mod_cast Nat.sub_pos_of_lt hklt
    have hright :
        0 < θ * (((m + N) - k : ℝ) / (m + N + 1 : ℝ)) := by
      have hden : 0 < (m + N + 1 : ℝ) := by
        positivity
      have hnum' : 0 < (m + N : ℝ) - k := by
        have hklt : (k : ℝ) < m + N := by
          exact_mod_cast (show k < m + N by omega)
        linarith
      exact mul_pos hθ (div_pos hnum' hden)
    -- every shifted Beta factor is still supported on `[0,1]`, so all absolute
    -- moments are finite.
    simpa [ν] using! integrableAbsPow_id_betaMeasure_of_pos hleft hright p
  have hm :
      ∀ p : ℕ,
        Tendsto (fun m ↦ moment id p (ν m : Measure ℝ)) atTop
          (nhds (moment id p (μ : Measure ℝ))) := by
    intro p
    -- The one-dimensional moments converge by the scalar Beta computation above.
    simpa [ν, μ] using! tendsto_shiftedSelectedBetaMoment θ hθ (k := k) (N := N) hkN p
  have hExp :
      Integrable (fun x : ℝ ↦ Real.exp ((1 : ℝ) * |x|)) (betaMeasure 1 θ) :=
    integrableExpAbs_id_betaMeasure_of_pos zero_lt_one hθ zero_lt_one
  have hdet : Measure.IsMomentDeterminate (μ : Measure ℝ) := by
    -- One exponential moment is enough for the moment-determinacy
    -- criterion.
    exact
      (method_of_moments_of_integrable_exp_abs
        (μ : Measure ℝ) zero_lt_one hExp).2
  exact MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_moments_of_determinate hfinite hm hdet

/-- Once the whole finite window lies below the shifted index `N`, the
restricted embedded input law at time `m + N` is exactly the product of the shifted Beta factors.
-/
private theorem windowInputLaw_eq_shiftedSelectedBetaFactorPi
    (θ : ℝ) (hθ : 0 < θ) (I : Finset ℕ) {N : ℕ}
    (hI : ∀ i : I, (i : ℕ) < N) (m : ℕ) :
    ProbabilityMeasure.mapAEMeasurable
      (ProbabilityMeasure.mapAEMeasurable
        (⟨finiteSizeBiasedDirichletInputMeasure θ (m + N),
          isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ (m + N)⟩ :
            ProbabilityMeasure (Fin (m + N) → ℝ))
        (measurable_padStickBreakingInput (m + N)).aemeasurable)
      (Finset.measurable_restrict I).aemeasurable
    =
      ProbabilityMeasure.pi (fun i : I ↦
        shiftedSelectedBetaFactorProbabilityMeasure θ hθ (i : ℕ) N m (hI i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map I.restrict
    (Measure.map (padStickBreakingInput (m + N))
      (finiteSizeBiasedDirichletInputMeasure θ (m + N))) = _
  rw [Measure.map_map (Finset.measurable_restrict I)
    (measurable_padStickBreakingInput (m + N))]
  have hI' : ∀ i : I, (i : ℕ) < m + N := by
    intro i
    exact lt_of_lt_of_le (hI i) (Nat.le_add_left N m)
  -- The earlier finite-window transport lemma already gives the required product
  -- law once the shifted index `m + N` is frozen.
  simpa [ProbabilityMeasure.toMeasure_pi, shiftedSelectedBetaFactorProbabilityMeasure,
    add_assoc, add_left_comm, add_comm] using!
    (map_restrict_paddedInput_eq_pi θ hθ (n := m + N) I hI')

/-- Every fixed finite restriction of the embedded input law converges weakly to the
corresponding finite `Beta(1, θ)` product law. -/
private theorem tendsto_finiteWindow_inputEmbeddingLaw
    (θ : ℝ) (hθ : 0 < θ) (I : Finset ℕ) :
    Tendsto
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable
            (⟨finiteSizeBiasedDirichletInputMeasure θ n,
              isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
                ProbabilityMeasure (Fin n → ℝ))
            (measurable_padStickBreakingInput n).aemeasurable)
          (Finset.measurable_restrict I).aemeasurable)
      atTop
      (nhds
        (ProbabilityMeasure.pi fun _ : I ↦
          (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
            ProbabilityMeasure ℝ))) := by
  classical
  let N : ℕ := I.sup id + 1
  have hI : ∀ i : I, (i : ℕ) < N := by
    intro i
    have hi_le : (i : ℕ) ≤ I.sup id := by
      exact Finset.le_sup (f := id) i.2
    exact Nat.lt_succ_of_le hi_le
  rw [← tendsto_add_atTop_iff_nat N]
  have hcoords :
      Tendsto
        (fun m : ℕ ↦ fun i : I ↦
          shiftedSelectedBetaFactorProbabilityMeasure θ hθ (i : ℕ) N m (hI i))
        atTop
        (nhds
          (fun _ : I ↦
            (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
              ProbabilityMeasure ℝ))) := by
    refine (tendsto_pi_nhds (A := fun _ : I ↦ ProbabilityMeasure ℝ)).2 ?_
    intro i
    -- Each fixed coordinate of the finite window converges by the one-dimensional
    -- weak convergence theorem for the shifted Beta factors.
    exact tendsto_shiftedSelectedBetaFactor θ hθ (k := (i : ℕ)) (N := N) (hI i)
  have hpi :
      Tendsto
        (fun m : ℕ ↦
          ProbabilityMeasure.pi (fun i : I ↦
            shiftedSelectedBetaFactorProbabilityMeasure θ hθ (i : ℕ) N m (hI i)))
        atTop
        (nhds
          (ProbabilityMeasure.pi fun _ : I ↦
            (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
              ProbabilityMeasure ℝ))) := by
    -- The finite product map on probability measures is continuous, so
    -- coordinatewise convergence upgrades to convergence of the whole window law.
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hcoords
  have hrewrite :
      (fun m : ℕ ↦
        ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable
            (⟨finiteSizeBiasedDirichletInputMeasure θ (m + N),
              isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ (m + N)⟩ :
                ProbabilityMeasure (Fin (m + N) → ℝ))
            (measurable_padStickBreakingInput (m + N)).aemeasurable)
          (Finset.measurable_restrict I).aemeasurable) =
        (fun m : ℕ ↦
          ProbabilityMeasure.pi (fun i : I ↦
            shiftedSelectedBetaFactorProbabilityMeasure θ hθ (i : ℕ) N m (hI i))) := by
    funext m
    -- Shifting by `N` makes the window law exactly equal to the product of the
    -- shifted scalar factors.
    simpa [N] using windowInputLaw_eq_shiftedSelectedBetaFactorPi θ hθ I hI m
  rw [hrewrite]
  exact hpi

/-- A cluster point of the embedded finite input laws is determined by
the limiting finite-window product laws. -/
private theorem inputEmbeddingLawClusterPt_eq_of_finiteWindow_tendsto
    (θ : ℝ) (hθ : 0 < θ)
    {Q : ProbabilityMeasure (ℕ → ℝ)}
    (hQ : MapClusterPt Q atTop
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (⟨finiteSizeBiasedDirichletInputMeasure θ n,
            isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
              ProbabilityMeasure (Fin n → ℝ))
          (measurable_padStickBreakingInput n).aemeasurable))
    (hfd :
      ∀ I : Finset ℕ,
        Tendsto
          (fun n ↦
            ProbabilityMeasure.mapAEMeasurable
              (ProbabilityMeasure.mapAEMeasurable
                (⟨finiteSizeBiasedDirichletInputMeasure θ n,
                  isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
                    ProbabilityMeasure (Fin n → ℝ))
                (measurable_padStickBreakingInput n).aemeasurable)
              (Finset.measurable_restrict I).aemeasurable)
          atTop
          (nhds
            (ProbabilityMeasure.pi fun _ : I ↦
              (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
                ProbabilityMeasure ℝ)))) :
    Q =
      (⟨Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ,
        by
          let factor : ProbabilityMeasure ℝ :=
            ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
          exact (inferInstance :
            IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ)))⟩ : ProbabilityMeasure (ℕ → ℝ)) := by
  let nu : ℕ → ProbabilityMeasure (ℕ → ℝ) := fun n ↦
    ProbabilityMeasure.mapAEMeasurable
      (⟨finiteSizeBiasedDirichletInputMeasure θ n,
        isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
          ProbabilityMeasure (Fin n → ℝ))
      (measurable_padStickBreakingInput n).aemeasurable
  let nuLimit : ProbabilityMeasure (ℕ → ℝ) :=
    ⟨Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ,
      by
        let factor : ProbabilityMeasure ℝ :=
          ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
        exact (inferInstance :
          IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ)))⟩
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hQ
  have hrestrictQ :
      ∀ I : Finset ℕ,
        ProbabilityMeasure.mapAEMeasurable Q (Finset.measurable_restrict I).aemeasurable =
          ProbabilityMeasure.pi fun _ : I ↦
            (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
              ProbabilityMeasure ℝ) := by
    intro I
    have hQI :
        Tendsto
          (fun k ↦ ProbabilityMeasure.mapAEMeasurable (nu (ψ k)) (Finset.measurable_restrict I).aemeasurable)
          atTop
          (nhds (ProbabilityMeasure.mapAEMeasurable Q (Finset.measurable_restrict I).aemeasurable)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun k ↦ nu (ψ k)) Q hψtendsto (Finset.continuous_restrict I)
    have hPI :
        Tendsto
          (fun k ↦ ProbabilityMeasure.mapAEMeasurable (nu (ψ k)) (Finset.measurable_restrict I).aemeasurable)
          atTop
          (nhds
            (ProbabilityMeasure.pi fun _ : I ↦
              (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
                ProbabilityMeasure ℝ))) :=
      (hfd I).comp hψmono.tendsto_atTop
    -- The restricted subsequence has the same limit seen from the cluster point and
    -- from the already-proved finite-window convergence, so the two limits coincide.
    exact tendsto_nhds_unique hQI hPI
  have hfamily :
      (fun I : Finset ℕ ↦ Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (Q : Measure (ℕ → ℝ))) =
        (fun I : Finset ℕ ↦
          Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (nuLimit : Measure (ℕ → ℝ))) := by
    funext I
    have hQI :
        Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (Q : Measure (ℕ → ℝ)) =
          Measure.pi (fun _ : I ↦ betaMeasure 1 θ) := by
      exact congrArg (fun μ : ProbabilityMeasure (I → ℝ) => (μ : Measure (I → ℝ)))
        (hrestrictQ I)
    have hnuLimitI :
        Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (nuLimit : Measure (ℕ → ℝ)) =
          Measure.pi (fun _ : I ↦ betaMeasure 1 θ) := by
      let betaPM : ℕ → ProbabilityMeasure ℝ := fun _ ↦
        ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
      change Measure.map I.restrict (Measure.infinitePi fun i : ℕ ↦ (betaPM i : Measure ℝ)) =
        Measure.pi (fun i : I ↦ (betaPM i : Measure ℝ))
      exact Measure.infinitePi_map_restrict (μ := fun i : ℕ ↦ (betaPM i : Measure ℝ)) (I := I)
    exact hQI.trans hnuLimitI.symm
  have hprojQ :
      IsProjectiveLimit
        (Q : Measure (ℕ → ℝ))
        (fun I : Finset ℕ ↦ Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (Q : Measure (ℕ → ℝ))) := by
    simpa using
      (ProbabilityTheory.isProjectiveLimit_map
        (P := (Q : Measure (ℕ → ℝ)))
        (X := fun i (ω : ℕ → ℝ) ↦ ω i)
        (hX := (aemeasurable_id :
          AEMeasurable (fun ω : ℕ → ℝ ↦ ω) (Q : Measure (ℕ → ℝ)))))
  have hprojNuLimit :
      IsProjectiveLimit
        (nuLimit : Measure (ℕ → ℝ))
        (fun I : Finset ℕ ↦
          Measure.map (fun ω : ℕ → ℝ ↦ I.restrict ω) (nuLimit : Measure (ℕ → ℝ))) := by
    simpa [nuLimit] using
      (ProbabilityTheory.isProjectiveLimit_map
        (P := (nuLimit : Measure (ℕ → ℝ)))
        (X := fun i (ω : ℕ → ℝ) ↦ ω i)
        (hX := (aemeasurable_id :
          AEMeasurable (fun ω : ℕ → ℝ ↦ ω) (nuLimit : Measure (ℕ → ℝ)))))
  -- Equality of all finite restrictions identifies the full law by uniqueness of
  -- projective limits.
  have hQeq : Q = nuLimit := by
    apply ProbabilityMeasure.toMeasure_injective
    refine hprojQ.unique ?_
    simpa [hfamily] using hprojNuLimit
  simpa [nuLimit] using hQeq

/-- For `θ > 0`, the padded finite size-biased Dirichlet input laws converge weakly to the
i.i.d. `Beta(1, θ)` product law on `ℕ → ℝ`. -/
theorem tendsto_paddedSizeBiasedDirichletInputLaw
    (θ : ℝ) (hθ : 0 < θ) :
    Tendsto
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (⟨finiteSizeBiasedDirichletInputMeasure θ n,
            isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
              ProbabilityMeasure (Fin n → ℝ))
          (measurable_padStickBreakingInput n).aemeasurable)
      atTop
      (nhds
        (⟨Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ,
          by
            let factor : ProbabilityMeasure ℝ :=
              ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
            exact (inferInstance :
              IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ)))⟩ : ProbabilityMeasure (ℕ → ℝ))) := by
  let nu : ℕ → ProbabilityMeasure (ℕ → ℝ) := fun n ↦
    ProbabilityMeasure.mapAEMeasurable
      (⟨finiteSizeBiasedDirichletInputMeasure θ n,
        isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
          ProbabilityMeasure (Fin n → ℝ))
      (measurable_padStickBreakingInput n).aemeasurable
  let nuLimit : ProbabilityMeasure (ℕ → ℝ) :=
    ⟨Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ,
      by
        let factor : ProbabilityMeasure ℝ :=
          ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
        exact (inferInstance :
          IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ)))⟩
  have hfd :
      ∀ I : Finset ℕ,
        Tendsto
          (fun n ↦ ProbabilityMeasure.mapAEMeasurable (nu n) (Finset.measurable_restrict I).aemeasurable)
          atTop
          (nhds
            (ProbabilityMeasure.pi fun _ : I ↦
              (⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩ :
                ProbabilityMeasure ℝ))) := by
    intro I
    simpa [nu] using tendsto_finiteWindow_inputEmbeddingLaw θ hθ I
  have hTightImage :
      IsTightMeasureSet (((↑) : ProbabilityMeasure (ℕ → ℝ) → Measure (ℕ → ℝ)) '' Set.range nu) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let K : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1)
    refine ⟨K, ?_, ?_⟩
    · -- The common support set is the compact product cube `[0,1]^ℕ`.
      simpa [K] using
        (isCompact_univ_pi fun _ : ℕ ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    · intro μ hμ
      rcases hμ with ⟨ρ, ⟨n, rfl⟩, rfl⟩
      have hzero : (nu n : Measure (ℕ → ℝ)) Kᶜ = 0 := by
        exact map_paddedDirichletInput_compl_unitCube θ hθ n
      rw [hzero]
      exact bot_le
  have hcompact : IsCompact (closure (Set.range nu)) :=
    isCompact_closure_of_isTightMeasureSet (S := Set.range nu) hTightImage
  have hnu :
      Tendsto nu atTop (nhds nuLimit) := by
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩
    · intro Q hQmem hQcluster
      exact inputEmbeddingLawClusterPt_eq_of_finiteWindow_tendsto θ hθ hQcluster hfd
  simpa [nu, nuLimit] using hnu

-- Proof sketch: use the convergence of the Beta parameters
-- `Beta(1 + θ/(n+1), θ (n-i)/(n+1)) ⇒ Beta(1, θ)` for each fixed coordinate, combine this with
-- independence of the product input laws, and then apply the continuous mapping theorem to the
-- finite and infinite stick-breaking maps.
/-- For `θ > 0`, the laws of the finite size-biased symmetric Dirichlet stick-breaking
sequences converge weakly on `ℕ → ℝ` to the `GEM_θ` law. -/
theorem tendsto_finiteSizeBiasedDirichletProbabilityMeasure
    (θ : ℝ) (hθ : 0 < θ) :
    Tendsto
      (fun n ↦ finiteSizeBiasedDirichletProbabilityMeasure θ hθ n)
      atTop
      (nhds (gemProbabilityMeasure θ hθ)) := by
  let nuLimit : ProbabilityMeasure (ℕ → ℝ) :=
    ⟨Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ,
      by
        let factor : ProbabilityMeasure ℝ :=
          ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
        exact (inferInstance :
          IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ)))⟩
  have hν :
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (⟨finiteSizeBiasedDirichletInputMeasure θ n,
              isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
                ProbabilityMeasure (Fin n → ℝ))
            (measurable_padStickBreakingInput n).aemeasurable)
        atTop
        (nhds nuLimit) := by
    simpa [nuLimit] using tendsto_paddedSizeBiasedDirichletInputLaw θ hθ
  have hmap :
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (ProbabilityMeasure.mapAEMeasurable
              (⟨finiteSizeBiasedDirichletInputMeasure θ n,
                isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
                ProbabilityMeasure (Fin n → ℝ))
              (measurable_padStickBreakingInput n).aemeasurable)
            continuous_gemStickBreaking.measurable.aemeasurable)
        atTop
        (nhds
          (ProbabilityMeasure.mapAEMeasurable nuLimit continuous_gemStickBreaking.measurable.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (⟨finiteSizeBiasedDirichletInputMeasure θ n,
            isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
              ProbabilityMeasure (Fin n → ℝ))
          (measurable_padStickBreakingInput n).aemeasurable)
      nuLimit hν continuous_gemStickBreaking
  have hfinite :
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable
            (⟨finiteSizeBiasedDirichletInputMeasure θ n,
              isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩ :
                ProbabilityMeasure (Fin n → ℝ))
            (measurable_padStickBreakingInput n).aemeasurable)
          continuous_gemStickBreaking.measurable.aemeasurable) =
        (fun n ↦ finiteSizeBiasedDirichletProbabilityMeasure θ hθ n) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map gemStickBreaking
      (Measure.map (padStickBreakingInput n) (finiteSizeBiasedDirichletInputMeasure θ n)) = _
    rw [finiteSizeBiasedDirichletProbabilityMeasure_toMeasure, finiteSizeBiasedDirichletLaw_def,
      Measure.map_map continuous_gemStickBreaking.measurable (measurable_padStickBreakingInput n)]
    congr 1
    funext v
    simpa [Function.comp] using
      (paddedFiniteStickBreaking_eq_gemStickBreaking n v).symm
  have hlimit :
      ProbabilityMeasure.mapAEMeasurable nuLimit continuous_gemStickBreaking.measurable.aemeasurable =
        gemProbabilityMeasure θ hθ := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map gemStickBreaking (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ) = _
    rw [gemProbabilityMeasure_toMeasure, gemMeasure_def]
  -- Once the input laws live on the fixed sequence space, the continuous-mapping
  -- theorem transfers their convergence through the GEM stick-breaking map.
  simpa [hfinite, hlimit] using hmap

end ProbabilityTheory
