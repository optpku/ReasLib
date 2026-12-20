/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace.WeakConvergence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Ring

/-!
# Rescaled Galton–Watson path laws

At positive scale `n`, the population is divided by `n` and linearly
interpolated between generation times spaced by `1 / n`. This defines a
measurable map into continuous path space, whose pushforward is the
rescaled path law.

Tightness and convergence at every finite tuple of times imply weak
convergence of these path laws to the law of a continuous target with
Feller branching marginals. The target conditions specify its initial
value and the one-time Laplace transforms.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped BrownianPathSpace NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The piecewise linearly interpolated population path from the discrete Galton–Watson
coordinates `Z`, with time sped up by `n` and population divided by `n` for positive `n`.
At scale zero the path is constant at the initial population. -/
@[expose] def rescaledGaltonWatsonPathFun {Ω : Type u} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : NNReal → ℝ :=
  if _h : n = 0 then
    fun _ ↦ (Z 0 ω : ℝ)
  else
    fun t ↦
      let x : ℝ := (n : ℝ) * (t : ℝ)
      let k : ℕ := Nat.floor x
      (((k + 1 : ℝ) - x) * (Z k ω : ℝ) + (x - k) * (Z (k + 1) ω : ℝ)) / n

/-- The linearly interpolated and rescaled population path is continuous on `[0, ∞)`. -/
theorem continuous_rescaledGaltonWatsonPathFun :
  {Ω : Type u} → [MeasurableSpace Ω] →
    (Z : ℕ → Ω → ℕ) → (n : ℕ) → (ω : Ω) →
      Continuous (rescaledGaltonWatsonPathFun Z n ω) := by
  intro Ω _ Z n ω
  by_cases hn : n = 0
  · simp [rescaledGaltonWatsonPathFun, hn, continuous_const]
  let x : NNReal → ℝ := fun t ↦ (n : ℝ) * (t : ℝ)
  have hx : Continuous x := continuous_const.mul NNReal.continuous_coe
  have hx_nonneg (t : NNReal) : 0 ≤ x t :=
    mul_nonneg (Nat.cast_nonneg n) t.coe_nonneg
  let interval (k : ℕ) : Set ℝ := Set.Icc (k : ℝ) (k + 1)
  have hfinite : LocallyFinite interval := by
    intro y
    refine ⟨Set.Iio (y + 1), Iio_mem_nhds (lt_add_of_pos_right y zero_lt_one), ?_⟩
    refine (Set.finite_Iic (Nat.floor (y + 1))).subset ?_
    rintro k ⟨z, hz, hzy⟩
    exact Nat.le_floor (hz.1.trans hzy.le)
  have hcover : (⋃ k, x ⁻¹' interval k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact Set.mem_iUnion.mpr ⟨Nat.floor (x t), Nat.floor_le (hx_nonneg t),
      (Nat.lt_floor_add_one (x t)).le⟩
  refine (hfinite.preimage_continuous hx).continuous hcover
    (fun _ ↦ isClosed_Icc.preimage hx) ?_
  intro k
  let affine : NNReal → ℝ := fun t ↦
    (((k + 1 : ℝ) - x t) * (Z k ω : ℝ) + (x t - k) * (Z (k + 1) ω : ℝ)) / n
  have haffine : Continuous affine :=
    (((continuous_const.sub hx).mul continuous_const).add
      ((hx.sub continuous_const).mul continuous_const)).div_const _
  refine haffine.continuousOn.congr ?_
  intro t ht
  change (k : ℝ) ≤ x t ∧ x t ≤ (k : ℝ) + 1 at ht
  simp only [rescaledGaltonWatsonPathFun, dite_eq_right hn]
  change (((Nat.floor (x t) + 1 : ℝ) - x t) * (Z (Nat.floor (x t)) ω : ℝ) +
    (x t - Nat.floor (x t)) * (Z (Nat.floor (x t) + 1) ω : ℝ)) / n = affine t
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · rw [(Nat.floor_eq_iff (hx_nonneg t)).2 ⟨ht.1, hlt⟩]
  · have hfloor : Nat.floor (x t) = k + 1 := by
      rw [heq, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.floor_natCast]
    change _ = (((k + 1 : ℝ) - x t) * (Z k ω : ℝ) +
      (x t - k) * (Z (k + 1) ω : ℝ)) / n
    rw [hfloor, heq, Nat.cast_add, Nat.cast_one]
    ring

/-- The rescaled Galton–Watson population path as an element of `C([0, ∞), ℝ)`. -/
@[expose] def rescaledGaltonWatsonPath {Ω : Type u} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℕ) (n : ℕ) : Ω → BrownianPathSpace :=
  fun ω ↦ ⟨rescaledGaltonWatsonPathFun Z n ω, continuous_rescaledGaltonWatsonPathFun Z n ω⟩

/-- Evaluating the bundled population path at time `t` gives the pointwise interpolation. -/
theorem rescaledGaltonWatsonPath_apply {Ω : Type u} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (t : NNReal) :
    rescaledGaltonWatsonPath Z n ω t = rescaledGaltonWatsonPathFun Z n ω t :=
  rfl

/-- The rescaled Galton–Watson path is a measurable `C([0, ∞), ℝ)`-valued random variable
when each discrete population coordinate is measurable. -/
theorem measurable_rescaledGaltonWatsonPath :
  {Ω : Type u} → [MeasurableSpace Ω] → {Z : ℕ → Ω → ℕ} →
    (hZ_meas : ∀ k : ℕ, Measurable (Z k)) → (n : ℕ) →
      Measurable (rescaledGaltonWatsonPath Z n) := by
  intro Ω _ Z hZ_meas n
  change Measurable[inferInstance, borel BrownianPathSpace] (rescaledGaltonWatsonPath Z n)
  rw [← continuousPathSpace_comap_pi_eq_borel]
  refine measurable_comap_iff.mpr (Measurable.of_eval fun t ↦ ?_)
  change Measurable (fun ω ↦ rescaledGaltonWatsonPathFun Z n ω t)
  have hcast : Measurable (fun m : ℕ ↦ (m : ℝ)) := measurable_of_countable _
  by_cases hn : n = 0
  · simpa [rescaledGaltonWatsonPathFun, hn, Function.comp_def] using hcast.comp (hZ_meas 0)
  · let x : ℝ := (n : ℝ) * (t : ℝ)
    let k := Nat.floor x
    have hk (j : ℕ) : Measurable (fun ω ↦ (Z j ω : ℝ)) := hcast.comp (hZ_meas j)
    simp only [rescaledGaltonWatsonPathFun, dite_eq_right hn]
    change Measurable (fun ω ↦
      (((k + 1 : ℝ) - x) * (Z k ω : ℝ) + (x - k) * (Z (k + 1) ω : ℝ)) / n)
    exact (((measurable_const (a := (k + 1 : ℝ) - x)).mul (hk k)).add
      ((measurable_const (a := x - k)).mul (hk (k + 1)))).div
      (measurable_const (a := (n : ℝ)))

/-- The probability law of the linearly interpolated and rescaled Galton–Watson path,
obtained by pushing forward `P`. -/
@[expose] noncomputable def rescaledGaltonWatsonPathLaw {Ω : Type u} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) (hZ_meas : ∀ k : ℕ, Measurable (Z k))
    (n : ℕ) : ProbabilityMeasure BrownianPathSpace :=
  BrownianPathSpace.law P (rescaledGaltonWatsonPath Z n)
    (measurable_rescaledGaltonWatsonPath hZ_meas n)

/-- The Feller branching marginal conditions from initial value `x` require that `Y` start
at `x` almost surely and have Laplace transform
`exp (-l * x / (l * t + 1))` at every nonnegative time `t` and Laplace parameter `l`. -/
@[expose] def HasFellerBranchingMarginals {Ω : Type u} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : Ω → BrownianPathSpace) (x : NNReal) : Prop :=
  (P : Measure Ω) {ω | Y ω 0 = (x : ℝ)} = 1 ∧
    ∀ t l : NNReal,
      ∫ ω, Real.exp (-((l : ℝ) * Y ω t)) ∂(P : Measure Ω) =
        Real.exp (-((l : ℝ) * (x : ℝ)) / (((l : ℝ) * (t : ℝ)) + 1))

/-- The laws of the rescaled Galton–Watson paths converge weakly to the law of a measurable
continuous path `Y` with Feller branching marginals started from `x` if the path laws are tight
and their finite-dimensional marginals converge to those of `Y` at every finite tuple of times. -/
theorem tendsto_rescaledGaltonWatsonPathLaw
    {Ω : ℕ → Type u} [∀ n : ℕ, MeasurableSpace (Ω n)]
    {Ω' : Type v} [MeasurableSpace Ω']
    (x : NNReal)
    (PZ : (n : ℕ) → ProbabilityMeasure (Ω n))
    (Z : (n : ℕ) → ℕ → Ω n → ℕ)
    (hZ_meas : ∀ n k : ℕ, Measurable (Z n k))
    (PY : ProbabilityMeasure Ω')
    (Y : Ω' → BrownianPathSpace)
    (hY_meas : Measurable Y)
    (hY : HasFellerBranchingMarginals PY Y x)
    (hfdd :
      ∀ m : ℕ, ∀ times : Fin (m + 1) → NNReal,
        Tendsto
          (fun n ↦
            BrownianPathSpace.marginal
              (rescaledGaltonWatsonPathLaw (PZ n) (Z n) (hZ_meas n) n) times)
          atTop
          (𝓝
            (BrownianPathSpace.marginal
              (BrownianPathSpace.law PY Y hY_meas) times)))
    (htight :
      IsTightMeasureSet
        (Set.range fun n ↦
          (rescaledGaltonWatsonPathLaw (PZ n) (Z n) (hZ_meas n) n : Measure BrownianPathSpace))) :
    Tendsto
      (fun n ↦ rescaledGaltonWatsonPathLaw (PZ n) (Z n) (hZ_meas n) n)
      atTop
      (𝓝 (BrownianPathSpace.law PY Y hY_meas)) := by
  have _ : HasFellerBranchingMarginals PY Y x := hY
  exact
    (BrownianPathSpace.tendsto_iff_marginals_tendsto_and_tight
      (BrownianPathSpace.law PY Y hY_meas)
      (fun n ↦ rescaledGaltonWatsonPathLaw (PZ n) (Z n) (hZ_meas n) n)).mp
      ⟨hfdd, htight⟩

/-- At each positive integer scale `N`, speed up the Galton–Watson population by `N`,
divide it by `N`, and linearly interpolate the resulting path. If these path laws are tight
and their marginals at every finite tuple of times converge to those of the measurable
continuous path `Y`, then the path laws converge weakly to the law of `Y`. The target
has Feller branching marginals starting at `1`: its initial value is almost surely `1`
and its one-time Laplace transforms are those of Feller branching from `1`. -/
theorem tendsto_galtonWatson_to_feller_one
    {ΩN : ℕ+ → Type u} [∀ N : ℕ+, MeasurableSpace (ΩN N)]
    {Ω : Type v} [MeasurableSpace Ω]
    (PZ : (N : ℕ+) → ProbabilityMeasure (ΩN N))
    (Z : (N : ℕ+) → ℕ → ΩN N → ℕ)
    (hZ_meas : ∀ N : ℕ+, ∀ k : ℕ, Measurable (Z N k))
    (PY : ProbabilityMeasure Ω)
    (Y : Ω → BrownianPathSpace)
    (hY_meas : Measurable Y)
    (hY : HasFellerBranchingMarginals PY Y 1)
    (hfdd :
      ∀ m : ℕ, ∀ times : Fin (m + 1) → NNReal,
        Tendsto
          (fun N : ℕ+ ↦
            BrownianPathSpace.marginal
              (rescaledGaltonWatsonPathLaw (PZ N) (Z N) (hZ_meas N) (N : ℕ)) times)
          atTop
          (nhds
            (BrownianPathSpace.marginal
              (BrownianPathSpace.law PY Y hY_meas) times)))
    (htight :
      IsTightMeasureSet
        (Set.range fun N : ℕ+ ↦
          (rescaledGaltonWatsonPathLaw (PZ N) (Z N) (hZ_meas N) (N : ℕ) : Measure BrownianPathSpace))) :
    Tendsto
      (fun N : ℕ+ ↦ rescaledGaltonWatsonPathLaw (PZ N) (Z N) (hZ_meas N) (N : ℕ))
      atTop
      (nhds (BrownianPathSpace.law PY Y hY_meas)) := by
  have _ : HasFellerBranchingMarginals PY Y 1 := hY
  let μ : ℕ+ → ProbabilityMeasure BrownianPathSpace := fun N ↦
    rescaledGaltonWatsonPathLaw (PZ N) (Z N) (hZ_meas N) (N : ℕ)
  -- Reindex the whole law family so that the population and its scale stay synchronized.
  have reindex {β : Type} {f : ℕ+ → β} {l : Filter β} :
      Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
    have h := Filter.tendsto_map'_iff
      (f := f) (g := OrderIso.pnatIsoNat.symm) (x := atTop) (y := l)
    rw [OrderIso.pnatIsoNat.symm.map_atTop] at h
    simpa only [Function.comp_def, OrderIso.pnatIsoNat_symm_apply] using h
  have hfddNat (m : ℕ) (times : Fin (m + 1) → NNReal) :
      Tendsto
        (fun n : ℕ ↦ BrownianPathSpace.marginal (μ (Nat.succPNat n)) times)
        atTop
        (nhds (BrownianPathSpace.marginal (BrownianPathSpace.law PY Y hY_meas) times)) :=
    reindex.mp (hfdd m times)
  have htightNat :
      IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (μ (Nat.succPNat n) : Measure BrownianPathSpace)) :=
    htight.subset
      (Set.range_comp_subset_range Nat.succPNat (fun N ↦ (μ N : Measure BrownianPathSpace)))
  exact reindex.mpr
    ((BrownianPathSpace.tendsto_iff_marginals_tendsto_and_tight
      (BrownianPathSpace.law PY Y hY_meas) (fun n ↦ μ (Nat.succPNat n))).mp
      ⟨hfddNat, htightNat⟩)

end ProbabilityTheory
