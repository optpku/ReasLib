/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon entropy in a logarithmic base

This file defines Shannon entropy of a finite probability mass function
as the finite sum of `-p(e) log_b(p(e))`, stored in the extended reals.
A logarithmic base is positive and differs from one.

Jensen's inequality gives a nonnegative logarithmic ratio sum for positive
comparison weights summing to one. For a base greater than one, this yields
an upper bound on entropy by the cross-entropy against positive weights
whose total mass is at most one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

@[expose] public section

open scoped BigOperators

/-- The negative entropy summand is subadditive on nonnegative reals. -/
theorem Real.negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_add, Real.negMulLog_zero, zero_add]
    exact le_rfl
  rcases hb.eq_or_lt with rfl | hb
  · simp only [add_zero, Real.negMulLog_zero, add_zero]
    exact le_rfl
  have hla : Real.log a ≤ Real.log (a + b) :=
    Real.log_le_log ha (le_add_of_nonneg_right hb.le)
  have hlb : Real.log b ≤ Real.log (a + b) :=
    Real.log_le_log hb (le_add_of_nonneg_left ha.le)
  have hama : a * Real.log a ≤ a * Real.log (a + b) :=
    mul_le_mul_of_nonneg_left hla ha.le
  have hbmb : b * Real.log b ≤ b * Real.log (a + b) :=
    mul_le_mul_of_nonneg_left hlb hb.le
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog]
  nlinarith

namespace InformationTheory

/-- A valid real logarithmic base is positive and different from `1`. -/
structure LogBase where
  val : ℝ
  pos : 0 < val
  ne_one : val ≠ 1

namespace LogBase

/-- A natural radix of at least two has real value greater than one. -/
private theorem natCast_one_lt (b : ℕ) (hb : 2 ≤ b) : (1 : ℝ) < b := by
  have h : (1 : ℕ) < b := lt_of_lt_of_le one_lt_two hb
  exact_mod_cast h

/-- The logarithmic base attached to a natural number `b ≥ 2`. -/
def ofNat (b : ℕ) (hb : 2 ≤ b) : LogBase :=
  have h : (1 : ℝ) < b := by
    exact natCast_one_lt b hb
  ⟨b, zero_lt_one.trans h, ne_of_gt h⟩

end LogBase

end InformationTheory

namespace PMF

open InformationTheory

/-- The Shannon entropy of a finite PMF in the valid logarithmic base `b`,
given by the finite real sum embedded in `EReal`. -/
noncomputable def entropyInBase {E : Type*} [Fintype E] (p : PMF E) (b : LogBase) : EReal :=
  ((-∑ e : E, (p e).toReal * Real.logb b.val (p e).toReal : ℝ) : EReal)

/-- The real value of the base-dependent entropy is its defining finite Shannon sum. -/
@[simp] theorem entropyInBase_toReal_eq_sum {E : Type*} [Fintype E] (p : PMF E) (b : LogBase) :
    (p.entropyInBase b).toReal = -∑ e : E, (p e).toReal * Real.logb b.val (p e).toReal := by
  simp [entropyInBase]

/-- The real masses of a finite probability mass function sum to `1`. -/
theorem sum_toReal_eq_one {E : Type*} [Fintype E] (p : PMF E) :
    ∑ e : E, (p e).toReal = 1 := by
  have htsum :
      (∑' e : E, p e).toReal = ∑' e : E, (p e).toReal :=
    ENNReal.tsum_toReal_eq fun e ↦ p.apply_ne_top e
  rw [p.tsum_coe, ENNReal.toReal_one, tsum_fintype] at htsum
  exact htsum.symm

/-- Jensen's inequality for `x ↦ x * log x` gives a nonnegative log-ratio sum
`∑ p * log (p / w)` for a finite PMF `p` and positive weights `w` summing to one. -/
theorem sum_mul_log_ratio_nonneg {E : Type*} [Fintype E]
    (p : PMF E) (w : E → ℝ) (hw_sum : ∑ e : E, w e = 1) (hw_pos : ∀ e, 0 < w e) :
    0 ≤ ∑ e : E, (p e).toReal * Real.log ((p e).toReal / w e) := by
  let φ : ℝ → ℝ := fun x ↦ x * Real.log x
  have hconv : ConvexOn ℝ (Set.Ici 0) φ := by
    simpa [φ] using Real.convexOn_mul_log
  have hmem : ∀ e : E, ((p e).toReal / w e) ∈ Set.Ici (0 : ℝ) := by
    intro e
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt (hw_pos e))
  have hnonneg : ∀ e : E, 0 ≤ w e := by
    intro e
    exact le_of_lt (hw_pos e)
  have hj :=
    ConvexOn.map_sum_le (t := Finset.univ) (w := w)
      (p := fun e ↦ (p e).toReal / w e) hconv (fun e _ ↦ hnonneg e) hw_sum
      (fun e _ ↦ hmem e)
  have hweighted : ∑ e : E, w e * ((p e).toReal / w e) = 1 := by
    calc
      ∑ e : E, w e * ((p e).toReal / w e) = ∑ e : E, (p e).toReal := by
        apply Finset.sum_congr rfl
        intro e he
        field_simp [ne_of_gt (hw_pos e)]
      _ = 1 := sum_toReal_eq_one p
  have hkl :
      0 ≤ ∑ e : E, w e * (((p e).toReal / w e) * Real.log ((p e).toReal / w e)) := by
    have hj' :
        φ (∑ e : E, w e * ((p e).toReal / w e)) ≤
          ∑ e : E, w e * φ ((p e).toReal / w e) := by
      simpa [smul_eq_mul] using hj
    rw [hweighted] at hj'
    simpa [φ] using hj'
  have hrewrite :
      (∑ e : E, w e * (((p e).toReal / w e) * Real.log ((p e).toReal / w e))) =
        ∑ e : E, (p e).toReal * Real.log ((p e).toReal / w e) := by
    apply Finset.sum_congr rfl
    intro e he
    field_simp [ne_of_gt (hw_pos e)]
  rwa [hrewrite] at hkl

/-- For a base greater than one, positive weights `q` of total mass at most one bound the
finite Shannon entropy of `p` by `-∑ p(e) log_b q(e)`. -/
theorem entropyInBase_toReal_le_logSum_of_subprobability {E : Type*} [Fintype E]
    (p : PMF E) (b : LogBase) (hb : 1 < b.val) (q : E → ℝ)
    (hq_pos : ∀ e, 0 < q e)
    (hq_sum : ∑ e : E, q e ≤ 1) :
    (p.entropyInBase b).toReal ≤ -∑ e : E, (p e).toReal * Real.logb b.val (q e) := by
  classical
  let Q : ℝ := ∑ e : E, q e
  let w : E → ℝ := fun e ↦ q e / Q
  have hQ_pos : 0 < Q := by
    obtain ⟨e₀, _⟩ := p.support_nonempty
    calc
      0 < q e₀ := hq_pos e₀
      _ ≤ ∑ e : E, q e := by
        simpa [Q] using
          Finset.single_le_sum (fun e _ ↦ le_of_lt (hq_pos e)) (Finset.mem_univ e₀)
  have hQ_le_one : Q ≤ 1 := by
    simpa [Q] using hq_sum
  have hw_sum : ∑ e : E, w e = 1 := by
    calc
      ∑ e : E, w e = (∑ e : E, q e) / Q := by
        simp [w, Q, div_eq_mul_inv, Finset.sum_mul]
      _ = 1 := by
        simp [Q, hQ_pos.ne']
  have hw_pos : ∀ e : E, 0 < w e := by
    intro e
    exact div_pos (hq_pos e) hQ_pos
  have hkl_nonneg :
      0 ≤ ∑ e : E, (p e).toReal * Real.log ((p e).toReal / w e) :=
    sum_mul_log_ratio_nonneg p w hw_sum hw_pos
  have hratio :
      (∑ e : E, (p e).toReal * Real.log ((p e).toReal / w e)) =
        (∑ e : E, (p e).toReal * Real.log (p e).toReal) -
          ∑ e : E, (p e).toReal * Real.log (w e) := by
    calc
      ∑ e : E, (p e).toReal * Real.log ((p e).toReal / w e) =
          ∑ e : E,
            ((p e).toReal * Real.log (p e).toReal -
              (p e).toReal * Real.log (w e)) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hp : p e = 0
        · simp [hp]
        · rw [Real.log_div (ENNReal.toReal_pos hp (p.apply_ne_top e)).ne' (ne_of_gt (hw_pos e))]
          ring
      _ = _ := by
        rw [Finset.sum_sub_distrib]
  have hentropy_le_w :
      -∑ e : E, (p e).toReal * Real.log (p e).toReal ≤
        -∑ e : E, (p e).toReal * Real.log (w e) := by
    rw [hratio] at hkl_nonneg
    linarith
  have hw_eq :
      (-∑ e : E, (p e).toReal * Real.log (w e)) =
        (-∑ e : E, (p e).toReal * Real.log (q e)) + Real.log Q := by
    calc
      -∑ e : E, (p e).toReal * Real.log (w e) =
          -∑ e : E, ((p e).toReal * Real.log (q e) - (p e).toReal * Real.log Q) := by
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        rw [show w e = q e / Q by rfl, Real.log_div (ne_of_gt (hq_pos e)) (ne_of_gt hQ_pos)]
        ring
      _ = -((∑ e : E, (p e).toReal * Real.log (q e)) -
            ∑ e : E, (p e).toReal * Real.log Q) := by
        rw [Finset.sum_sub_distrib]
      _ = (-∑ e : E, (p e).toReal * Real.log (q e)) +
            ∑ e : E, (p e).toReal * Real.log Q := by
        ring
      _ = (-∑ e : E, (p e).toReal * Real.log (q e)) +
            Real.log Q * ∑ e : E, (p e).toReal := by
        congr 1
        calc
          ∑ e : E, (p e).toReal * Real.log Q = ∑ e : E, Real.log Q * (p e).toReal := by
            apply Finset.sum_congr rfl
            intro e he
            ring
          _ = Real.log Q * ∑ e : E, (p e).toReal := by
            rw [Finset.mul_sum]
      _ = (-∑ e : E, (p e).toReal * Real.log (q e)) + Real.log Q := by
        rw [sum_toReal_eq_one p]
        ring
  have hlogQ_nonpos : Real.log Q ≤ 0 := by
    exact Real.log_nonpos hQ_pos.le hQ_le_one
  have hnat :
      -∑ e : E, (p e).toReal * Real.log (p e).toReal ≤
        -∑ e : E, (p e).toReal * Real.log (q e) := by
    rw [hw_eq] at hentropy_le_w
    linarith
  have hcoeff_pos : 0 < (Real.log b.val)⁻¹ := by
    exact inv_pos.mpr (Real.log_pos hb)
  have hlogb :
      -∑ e : E, (p e).toReal * Real.logb b.val (p e).toReal ≤
        -∑ e : E, (p e).toReal * Real.logb b.val (q e) := by
    have hscaled := mul_le_mul_of_nonneg_right hnat hcoeff_pos.le
    simpa only [Real.logb, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← neg_mul]
      using hscaled
  simpa only [entropyInBase_toReal_eq_sum] using hlogb

end PMF
