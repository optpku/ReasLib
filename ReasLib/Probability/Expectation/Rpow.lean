/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RpowAdd
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Notation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Jensen's inequality for sums of roots

For `p > 1`, the map taking two nonnegative numbers to the `p`-th power
of the sum of their `p`-th roots is concave. For two integrable, almost
surely nonnegative random variables, its expectation is bounded above by
the value of the map at their expectations. The proof establishes
integrability by bounding the map by `2^(p - 1)` times the sum of its inputs.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

open MeasureTheory
open scoped ProbabilityTheory

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For `p > 1`, the pair power map on nonnegative coordinates is bounded by
`2^(p - 1)` times their sum. -/
private lemma nonnegRpowAddRpow_le_linear {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x.rpow (1 / p) + y.rpow (1 / p)).rpow p) ≤ (2 : ℝ) ^ (p - 1) * (x + y) := by
  let q : ℝ := 1 / p
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hqp : q * p = 1 := by
    dsimp [q]
    field_simp [hpne]
  -- This is the two-point power-mean bound specialized to `u = x^(1/p)` and `v = y^(1/p)`.
  have hmean := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin 2))) (f := ![x.rpow q, y.rpow q]) hp.le
    (by
      intro i hi
      fin_cases i
      · simpa using Real.rpow_nonneg hx q
      · simpa using Real.rpow_nonneg hy q)
  have hx_pow : (x.rpow q).rpow p = x := by
    calc
      (x.rpow q).rpow p = x.rpow (q * p) := by simpa using (Real.rpow_mul hx q p).symm
      _ = x := by simp [hqp]
  have hy_pow : (y.rpow q).rpow p = y := by
    calc
      (y.rpow q).rpow p = y.rpow (q * p) := by simpa using (Real.rpow_mul hy q p).symm
      _ = y := by simp [hqp]
  have hmean' :
      (x.rpow q + y.rpow q).rpow p ≤
        (2 : ℝ) ^ (p - 1) * ((x.rpow q).rpow p + (y.rpow q).rpow p) := by
    simpa [Fin.sum_univ_two, q] using hmean
  calc
    (x.rpow (1 / p) + y.rpow (1 / p)).rpow p
        = (x.rpow q + y.rpow q).rpow p := by rfl
    _ ≤ (2 : ℝ) ^ (p - 1) * ((x.rpow q).rpow p + (y.rpow q).rpow p) := hmean'
    _ = (2 : ℝ) ^ (p - 1) * (x + y) := by rw [hx_pow, hy_pow]

/-- For `p > 1`, the pair power map composed with two integrable, almost everywhere
nonnegative real functions is integrable. -/
private lemma integrable_nonnegRpowAddRpow_comp {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hX : Integrable X P) (hY : Integrable Y P) (hX_nonneg : 0 ≤ᵐ[P] X) (hY_nonneg : 0 ≤ᵐ[P] Y) :
    Integrable (fun ω ↦ Real.rpowAddRpow p (X ω, Y ω)) P := by
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hY_meas : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have h_meas :
      AEStronglyMeasurable (fun ω ↦ Real.rpowAddRpow p (X ω, Y ω)) P := by
    apply AEMeasurable.aestronglyMeasurable
    simpa [Real.rpowAddRpow] using
      (((hX_meas.pow_const (1 / p)).add (hY_meas.pow_const (1 / p))).pow_const p)
  have hmajorant : Integrable (fun ω ↦ (2 : ℝ) ^ (p - 1) * (X ω + Y ω)) P := by
    exact (hX.add hY).const_mul ((2 : ℝ) ^ (p - 1))
  have hbound :
      ∀ᵐ ω ∂P, ‖Real.rpowAddRpow p (X ω, Y ω)‖ ≤ (2 : ℝ) ^ (p - 1) * (X ω + Y ω) := by
    filter_upwards [hX_nonneg, hY_nonneg] with ω hXω hYω
    have hpoint := nonnegRpowAddRpow_le_linear hp hXω hYω
    have hsum_nonneg : 0 ≤ (X ω).rpow (1 / p) + (Y ω).rpow (1 / p) := by
      exact add_nonneg (Real.rpow_nonneg hXω _) (Real.rpow_nonneg hYω _)
    have hnonneg : 0 ≤ ((X ω).rpow (1 / p) + (Y ω).rpow (1 / p)).rpow p :=
      Real.rpow_nonneg hsum_nonneg p
    change |((X ω).rpow (1 / p) + (Y ω).rpow (1 / p)).rpow p| ≤
      (2 : ℝ) ^ (p - 1) * (X ω + Y ω)
    rw [abs_of_nonneg hnonneg]
    exact hpoint
  exact Integrable.mono' hmajorant h_meas hbound

/-- If `X` and `Y` are integrable and almost everywhere nonnegative real functions on a
probability space and `p ∈ (1, ∞)`, then Jensen's inequality for the concave map
`(x, y) ↦ (x^(1/p) + y^(1/p))^p` gives
`E[(X^(1/p) + Y^(1/p))^p] ≤ (E[X]^(1/p) + E[Y]^(1/p))^p`. -/
public theorem integral_rpow_add_rpow_le {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p : ℝ} (hp : 1 < p) (hX : Integrable X P)
    (hY : Integrable Y P) (hX_nonneg : 0 ≤ᵐ[P] X) (hY_nonneg : 0 ≤ᵐ[P] Y) :
    P[fun ω ↦ ((X ω).rpow (1 / p) + (Y ω).rpow (1 / p)).rpow p] ≤
      ((P[X]).rpow (1 / p) + (P[Y]).rpow (1 / p)).rpow p := by
  let g : ℝ × ℝ → ℝ := fun z ↦ Real.rpowAddRpow p z
  let F : Ω → ℝ × ℝ := fun ω ↦ (X ω, Y ω)
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hqnonneg : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
  have hg_cont : Continuous g := by
    -- Continuity is global because both exponents are nonnegative.
    dsimp [g, Real.rpowAddRpow]
    exact ((continuous_fst.rpow_const fun _ ↦ Or.inr hqnonneg).add
      (continuous_snd.rpow_const fun _ ↦ Or.inr hqnonneg)).rpow_const fun _ ↦ Or.inr hp0.le
  have hF_mem : ∀ᵐ ω ∂P, F ω ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
    filter_upwards [hX_nonneg, hY_nonneg] with ω hXω hYω
    exact ⟨hXω, hYω⟩
  have hF_int : Integrable F P := hX.prodMk hY
  have hg_int : Integrable (g ∘ F) P :=
    integrable_nonnegRpowAddRpow_comp hp hX hY hX_nonneg hY_nonneg
  have hJ := (Real.concaveOn_rpowAddRpow hp).le_map_integral hg_cont.continuousOn
    ((isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).prod isClosed_Ici)
    hF_mem hF_int hg_int
  -- Jensen reduces immediately to the stated expectation inequality once the pair integral is
  -- rewritten componentwise.
  simpa [Function.comp, g, F, Real.rpowAddRpow, integral_pair hX hY] using hJ

end ProbabilityTheory
