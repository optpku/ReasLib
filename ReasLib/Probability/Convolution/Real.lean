/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic
import ReasLib.Probability.Convolution

/-!
# Convolution powers and symmetrization of real laws

An affine change of variables commutes with a positive convolution power
when the translation is multiplied by the exponent. This gives an explicit
convolution root when a power is a positive-scale affine image of the
original law. Fixed positive convolution powers preserve weak convergence,
and a law with a Dirac convolution power is itself Dirac.

Convolving with the reflected law gives a symmetrization whose characteristic
function is the squared modulus of the original characteristic function.
A Dirac symmetrization also forces the original law to be Dirac.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

public section

open Filter
open scoped Topology ComplexConjugate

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

/-- Weak convergence of real probability laws is preserved by a fixed positive convolution
power. -/
theorem tendsto_pow_of_tendsto
    {ρ : ℕ+ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hρ : Tendsto ρ atTop (𝓝 μ)) (k : ℕ+) :
    Tendsto (fun n : ℕ+ ↦ ρ n ^ (k : ℕ)) atTop (𝓝 (μ ^ (k : ℕ))) := by
  suffices h : ∀ j : ℕ, Tendsto (fun n : ℕ+ ↦ ρ n ^ j) atTop (𝓝 (μ ^ j)) from h k
  intro j
  induction j with
  | zero => simpa only [pow_zero] using tendsto_const_nhds (x := (1 : ProbabilityMeasure ℝ))
  | succ j ih =>
      have hmul := (ProbabilityMeasure.continuous_mul (α := ℝ)).continuousAt.tendsto.comp
        (ih.prodMk_nhds hρ)
      simpa only [Function.comp_def, pow_succ] using hmul

/-- A non-Dirac law cannot acquire a Dirac convolution power. -/
lemma pow_ne_diracProba
    {σ : ProbabilityMeasure ℝ} (hσ_nontrivial : ∀ x : ℝ, σ ≠ diracProba x) (k : ℕ+) :
    ∀ x : ℝ, σ ^ (k : ℕ) ≠ diracProba x := by
  intro x hx
  -- pull the Dirac identity for the convolution power back to the original law.
  rcases eq_diracProba_of_convPow_eq_diracProba hx with ⟨y, hy⟩
  exact hσ_nontrivial y hy

/-- Reflect a real probability law across the origin. -/
@[expose] noncomputable def reflectedLaw (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν.map ((measurable_const.mul measurable_id).aemeasurable :
    AEMeasurable (fun x : ℝ ↦ (-1 : ℝ) * x) (ν : Measure ℝ))

/-- Symmetrize a real probability law by convolving it with its
reflection. -/
@[expose] noncomputable def symmetrizedLaw (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν * reflectedLaw ν

/-- Reflecting a law conjugates its characteristic function. -/
lemma charFun_reflectedLaw
    (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (reflectedLaw ν : Measure ℝ) t =
      conj (charFun (ν : Measure ℝ) t) := by
  -- Proof comment: reflection sends `t` to `-t`, and real characteristic functions conjugate
  -- under sign reversal.
  calc
    charFun (reflectedLaw ν : Measure ℝ) t
        = charFun (ν : Measure ℝ) ((-1 : ℝ) * t) := by
            exact
              (MeasureTheory.charFun_map_mul (μ := (ν : Measure ℝ)) (-1) t)
    _ = charFun (ν : Measure ℝ) (-t) := by simp
    _ = conj (charFun (ν : Measure ℝ) t) := MeasureTheory.charFun_neg t

/-- The symmetrized characteristic function is the product of the
original one with its complex conjugate. -/
lemma charFun_symmetrizedLaw
    (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (symmetrizedLaw ν : Measure ℝ) t =
      charFun (ν : Measure ℝ) t * conj (charFun (ν : Measure ℝ) t) := by
  -- Proof comment: convolution multiplies characteristic functions, and the reflected factor is
  -- the conjugate one.
  calc
    charFun (symmetrizedLaw ν : Measure ℝ) t
        = charFun (ν : Measure ℝ) t * charFun (reflectedLaw ν : Measure ℝ) t := by
            simpa [symmetrizedLaw] using
              (MeasureTheory.charFun_conv
                (μ := (ν : Measure ℝ))
                (ν := (reflectedLaw ν : Measure ℝ))
                t)
    _ = charFun (ν : Measure ℝ) t * conj (charFun (ν : Measure ℝ) t) := by
          rw [charFun_reflectedLaw]

/-- If the symmetrized law `μ * μ⁻` is Dirac, then `μ` itself is
already Dirac. -/
lemma eq_diracProba_of_symmetrizedLaw_eq_diracProba
    {μ : ProbabilityMeasure ℝ} {x : ℝ} (hσ : symmetrizedLaw μ = diracProba x) :
    ∃ y : ℝ, μ = diracProba y := by
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_antitone : Antitone fun k ↦ |t k| := by
    -- Proof comment: the reciprocal test sequence decreases monotonically to `0`.
    intro m n hmn
    simp only [t]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
      (Nat.one_div_le_one_div (α := ℝ) hmn)
  have ht : Tendsto t atTop (𝓝 0) := by
    -- Proof comment: the same reciprocal sequence tends to `0`.
    have hone :
        Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [t] using hone
  have ht_zero : Tendsto (fun k ↦ |t k|) atTop (𝓝 0) := by
    convert ht using 1
    ext k
    have hk : 0 ≤ t k := by
      dsimp [t]
      positivity
    exact abs_of_nonneg hk
  have ht_nonzero : ∀ k, t k ≠ 0 := by
    intro k
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [t, hk]
  have hφ_unit : ∀ k, ‖charFun (μ : Measure ℝ) (t k)‖ = 1 := by
    intro k
    have hσ_unit : ‖charFun (symmetrizedLaw μ : Measure ℝ) (t k)‖ = 1 := by
      -- Proof comment: a Dirac law has characteristic function of unit modulus everywhere.
      calc
        ‖charFun (symmetrizedLaw μ : Measure ℝ) (t k)‖
            = ‖charFun (diracProba x : Measure ℝ) (t k)‖ := by
                rw [hσ]
        _ = 1 := by
              simp [MeasureTheory.diracProba, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hsq : ‖charFun (μ : Measure ℝ) (t k)‖ ^ 2 = 1 := by
      calc
        ‖charFun (μ : Measure ℝ) (t k)‖ ^ 2
            = ‖charFun (μ : Measure ℝ) (t k) *
                conj (charFun (μ : Measure ℝ) (t k))‖ := by
                  rw [norm_mul, Complex.norm_conj, sq]
        _ = ‖charFun (symmetrizedLaw μ : Measure ℝ) (t k)‖ := by
              rw [← charFun_symmetrizedLaw]
        _ = 1 := hσ_unit
    have hnonneg : 0 ≤ ‖charFun (μ : Measure ℝ) (t k)‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hnonneg (by decide : (2 : ℕ) ≠ 0)).1 hsq
  obtain ⟨y, hy⟩ :=
    Measure.eq_dirac_of_norm_charFun_eq_one_along_zero ht_antitone ht_zero ht_nonzero hφ_unit
  refine ⟨y, ?_⟩
  -- Proof comment: upgrade the measure-level Dirac conclusion back to the probability-law owner.
  apply ProbabilityMeasure.toMeasure_injective
  simpa [MeasureTheory.diracProba] using hy

end MeasureTheory.ProbabilityMeasure
