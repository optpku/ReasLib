module

public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic

public section

open Filter
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- If a positive convolution power is a Dirac law, then the original
law is already a Dirac law. -/
theorem eq_diracProba_of_convPow_eq_diracProba
    {μ : ProbabilityMeasure ℝ} {n : ℕ+} {x : ℝ}
    (hpow : μ ^ (n : ℕ) = diracProba x) :
    ∃ y : ℝ, μ = diracProba y := by
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_antitone : Antitone fun k ↦ |t k| := by
    intro m n hmn
    -- The reciprocal sequence `1 / (n + 1)` decreases and stays nonnegative.
    simp only [t]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using
      (Nat.one_div_le_one_div (α := ℝ) hmn)
  have ht_zero : Tendsto (fun k ↦ |t k|) atTop (𝓝 0) := by
    -- The reciprocal sequence tends to `0`.
    have habs : (fun k ↦ |t k|) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      funext k
      have hk : 0 ≤ (k : ℝ) + 1 := by positivity
      dsimp [t]
      rw [abs_of_nonneg (one_div_nonneg.mpr hk)]
    rw [habs]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_nonzero : ∀ k, t k ≠ 0 := by
    intro k
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [t, hk]
  have hφ_unit : ∀ k, ‖charFun (μ : Measure ℝ) (t k)‖ = 1 := by
    intro k
    have hchar :
        charFun ((μ ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) (t k) =
          charFun (Measure.dirac x) (t k) := by
      simp [hpow, MeasureTheory.diracProba]
    rw [charFun_pow, charFun_dirac, Real.inner_apply] at hchar
    have hpow_one : ‖charFun (μ : Measure ℝ) (t k)‖ ^ (n : ℕ) = 1 := by
      simpa only [norm_pow, Complex.norm_exp_ofReal_mul_I] using congrArg norm hchar
    have hnonneg : 0 ≤ ‖charFun (μ : Measure ℝ) (t k)‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hnonneg n.ne_zero).1 hpow_one
  obtain ⟨y, hy⟩ :=
    Measure.eq_dirac_of_norm_charFun_eq_one_along_zero ht_antitone ht_zero ht_nonzero hφ_unit
  refine ⟨y, ?_⟩
  -- Upgrade the measure-level conclusion to the owner probability measure.
  apply ProbabilityMeasure.toMeasure_injective
  simpa [MeasureTheory.diracProba] using hy

/-- Affine pushforwards commute with positive convolution powers, with
the translation term accumulating linearly. -/
theorem pow_map_affine
    (μ : ProbabilityMeasure ℝ) (a c : ℝ) (n : ℕ+) :
    (map μ (measurable_affineMap a c).aemeasurable) ^ (n : ℕ) =
      map (μ ^ (n : ℕ)) (measurable_affineMap a ((n : ℝ) * c)).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  -- Decompose an affine map into a scaling followed by a translation.
  have hmap (ν : ProbabilityMeasure ℝ) (b : ℝ) :
      charFun ((map ν (measurable_affineMap a b).aemeasurable : ProbabilityMeasure ℝ) :
        Measure ℝ) t =
        charFun (ν : Measure ℝ) (a * t) * Complex.exp (↑(b * t) * Complex.I) := by
    rw [ProbabilityMeasure.toMeasure_map]
    rw [show (fun x : ℝ ↦ a * x + b) = (fun x : ℝ ↦ x + b) ∘ (fun x : ℝ ↦ a * x)
      from rfl, ← Measure.map_map]
    · rw [charFun_map_add_const, charFun_map_mul, Real.inner_apply]
    all_goals fun_prop
  rw [charFun_pow, hmap (μ ^ (n : ℕ)), charFun_pow]
  change (charFun ((map μ (measurable_affineMap a c).aemeasurable :
      ProbabilityMeasure ℝ) : Measure ℝ) t) ^ (n : ℕ) = _
  rw [hmap μ c, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- If the `n`th convolution power is an affine image of the law with positive scale,
inverting the scale and distributing the inverse translation across the `n` factors gives
an explicit `n`th convolution root of the law. -/
theorem map_affine_inv_pow_eq_self
    {μ : ProbabilityMeasure ℝ} {n : ℕ+} {a d : ℝ} (ha : 0 < a)
    (hpow : μ ^ (n : ℕ) = map μ (measurable_affineMap a d).aemeasurable) :
    let ν : ProbabilityMeasure ℝ :=
      map μ (measurable_affineMap a⁻¹ (-(a⁻¹ * d) / (n : ℝ))).aemeasurable
    ν ^ (n : ℕ) = μ := by
  let ν : ProbabilityMeasure ℝ :=
    map μ (measurable_affineMap a⁻¹ (-(a⁻¹ * d) / (n : ℝ))).aemeasurable
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast n.ne_zero
  -- Transport the convolution power through the inverse affine map.
  calc
    ν ^ (n : ℕ)
        = map (μ ^ (n : ℕ))
            (measurable_affineMap a⁻¹ ((n : ℝ) * (-(a⁻¹ * d) / (n : ℝ)))).aemeasurable := by
              simpa [ν] using
                pow_map_affine μ a⁻¹ (-(a⁻¹ * d) / (n : ℝ)) n
    _ = map (map μ (measurable_affineMap a d).aemeasurable)
          (measurable_affineMap a⁻¹ ((n : ℝ) * (-(a⁻¹ * d) / (n : ℝ)))).aemeasurable := by
            rw [hpow]
    _ = μ := by
          apply ProbabilityMeasure.toMeasure_injective
          -- Compose the affine map with its inverse normalization and simplify to `id`.
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_map
            (measurable_affineMap a⁻¹ ((n : ℝ) * (-(a⁻¹ * d) / (n : ℝ))))
            (measurable_affineMap a d)]
          have hcomp :
              ((fun x : ℝ ↦ a⁻¹ * x + (n : ℝ) * (-(a⁻¹ * d) / (n : ℝ))) ∘
                fun x : ℝ ↦ a * x + d) = fun x : ℝ ↦ x := by
            funext x
            simp [Function.comp, div_eq_mul_inv]
            field_simp [ha_ne, hn_ne]
            ring
          rw [hcomp]
          exact Measure.map_id (μ := (μ : Measure ℝ))

end MeasureTheory.ProbabilityMeasure
