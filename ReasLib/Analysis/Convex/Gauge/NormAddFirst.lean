/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Polar
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The planar gauge given by the norm plus the first coordinate

The Euclidean norm plus the first coordinate defines a closed gauge on
the plane. At a dual vector (a, b) with a > 0, its polar gauge equals
(a + b² / a) / 2. The polar is zero at the origin and infinite on the
rest of the closed half-plane a ≤ 0. Both gauges fail to be even.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace NormAddFirst

/-- The extended-real function on the plane given by the Euclidean norm plus the first coordinate. -/
@[expose] noncomputable def gauge (x : Fin 2 → ℝ) : EReal :=
  ((Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0) : ℝ)

/-- Rewrite `gauge` using the Euclidean norm on `ℝ²`. -/
lemma gauge_eq_norm_add_first (x : Fin 2 → ℝ) :
    gauge x =
      ((‖(EuclideanSpace.equiv (Fin 2) ℝ).symm x‖ + x 0 : ℝ) : EReal) := by
  classical
  set e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
  have hnorm :
      Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) = ‖e x‖ := by
    symm
    calc
      ‖e x‖ = Real.sqrt (∑ i : Fin 2, ‖(e x) i‖ ^ 2) := by
        simpa using (EuclideanSpace.norm_eq (x := e x))
      _ = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
        simp [e, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
          Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [gauge, hnorm, e]

/-- Convexity of `gauge` on `Set.univ`. -/
lemma convexFunctionOn :
    ConvexFunctionOn (S := (Set.univ : Set (Fin 2 → ℝ))) gauge := by
  classical
  have hconv_univ : Convex ℝ (Set.univ : Set (Fin 2 → ℝ)) := by
    simpa using (convex_univ : Convex ℝ (Set.univ : Set (Fin 2 → ℝ)))
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), gauge x ≠ (⊥ : EReal) := by
    intro x hx
    simp [gauge]
  refine (convexFunctionOn_iff_segment_inequality
      (C := (Set.univ : Set (Fin 2 → ℝ))) (f := gauge)
      hconv_univ hnotbot).2 ?_
  intro x hx y hy t ht0 ht1
  set e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
  have hlin :
      e ((1 - t) • x + t • y) = (1 - t) • e x + t • e y := by
    ext i
    simp [e, smul_eq_mul, add_comm]
  have hcoord :
      ((1 - t) • x + t • y) 0 = (1 - t) * x 0 + t * y 0 := by
    simp [smul_eq_mul, add_comm]
  have ht0' : 0 ≤ t := le_of_lt ht0
  have h1t : 0 ≤ 1 - t := by linarith
  have hnorm :
      ‖e ((1 - t) • x + t • y)‖ ≤ (1 - t) * ‖e x‖ + t * ‖e y‖ := by
    calc
      ‖e ((1 - t) • x + t • y)‖ = ‖(1 - t) • e x + t • e y‖ := by
        simp [hlin]
      _ ≤ ‖(1 - t) • e x‖ + ‖t • e y‖ := by
        simpa using norm_add_le ((1 - t) • e x) (t • e y)
      _ = |1 - t| * ‖e x‖ + |t| * ‖e y‖ := by
        simp [norm_smul]
      _ = (1 - t) * ‖e x‖ + t * ‖e y‖ := by
        simp [abs_of_nonneg ht0', abs_of_nonneg h1t]
  have hsum :
      ‖e ((1 - t) • x + t • y)‖ + ((1 - t) • x + t • y) 0 ≤
        (1 - t) * (‖e x‖ + x 0) + t * (‖e y‖ + y 0) := by
    have hsum' :
        ‖e ((1 - t) • x + t • y)‖ + ((1 - t) * x 0 + t * y 0) ≤
          (1 - t) * ‖e x‖ + t * ‖e y‖ + ((1 - t) * x 0 + t * y 0) := by
      exact add_le_add hnorm le_rfl
    have hdistrib :
        (1 - t) * ‖e x‖ + t * ‖e y‖ + ((1 - t) * x 0 + t * y 0) =
          (1 - t) * (‖e x‖ + x 0) + t * (‖e y‖ + y 0) := by
      ring_nf
    simpa [hcoord, hdistrib] using hsum'
  have hsumE :
      ((‖e ((1 - t) • x + t • y)‖ + ((1 - t) • x + t • y) 0 : ℝ) : EReal) ≤
        (((1 - t) * (‖e x‖ + x 0) + t * (‖e y‖ + y 0) : ℝ) : EReal) := by
    exact (EReal.coe_le_coe_iff).2 hsum
  simpa [gauge_eq_norm_add_first, EReal.coe_add, EReal.coe_mul, e]
    using hsumE

/-- Nonnegativity of `gauge`. -/
lemma nonneg (x : Fin 2 → ℝ) :
    (0 : EReal) ≤ gauge x := by
  have hsq : (x 0) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
    nlinarith
  have habs : |x 0| ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
    have h := Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using h
  have hneg : -x 0 ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) :=
    le_trans (neg_le_abs (x 0)) habs
  have h0 : 0 ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0 := by
    linarith
  have h0E :
      (0 : EReal) ≤ ((Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0 : ℝ) : EReal) := by
    exact_mod_cast h0
  simpa [gauge] using h0E

/-- Positive homogeneity of `gauge`. -/
lemma smul (x : Fin 2 → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    gauge (r • x) = (r : EReal) * gauge x := by
  classical
  set e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
  have hcoord : (r • x) 0 = r * x 0 := by
    simp [smul_eq_mul]
  have hlin : e (r • x) = r • e x := by
    ext i
    simp [e, smul_eq_mul]
  have habs : |r| = r := abs_of_nonneg hr
  calc
    gauge (r • x) =
        ((‖e (r • x)‖ + (r • x) 0 : ℝ) : EReal) := by
          exact gauge_eq_norm_add_first (r • x)
    _ = ((‖r • e x‖ + r * x 0 : ℝ) : EReal) := by
          simp [hlin, hcoord]
    _ = ((|r| * ‖e x‖ + r * x 0 : ℝ) : EReal) := by
          simp [norm_smul]
    _ = ((r * ‖e x‖ + r * x 0 : ℝ) : EReal) := by
          simp [habs]
    _ = ((r * (‖e x‖ + x 0) : ℝ) : EReal) := by
          ring_nf
    _ = (r : EReal) * ((‖e x‖ + x 0 : ℝ) : EReal) := by
          simp [EReal.coe_mul]
    _ = (r : EReal) * gauge x := by
          simp [gauge_eq_norm_add_first, e]

/-- The epigraph of `gauge` is closed. -/
lemma isClosed_epigraph :
    IsClosed (epigraph (S := (Set.univ : Set (Fin 2 → ℝ))) gauge) := by
  have hcont_left :
      Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) + p.1 0) := by
    have hcont0 : Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have hcont1 : Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 1) :=
      (continuous_apply 1).comp continuous_fst
    have hsq0 : Continuous (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0) ^ 2) :=
      hcont0.pow 2
    have hsq1 : Continuous (fun p : (Fin 2 → ℝ) × ℝ => (p.1 1) ^ 2) :=
      hcont1.pow 2
    have hsum : Continuous (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0) ^ 2 + (p.1 1) ^ 2) :=
      hsq0.add hsq1
    have hsqrt :
        Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
          Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2)) := by
      exact Real.continuous_sqrt.comp hsum
    exact hsqrt.add hcont0
  have hclosed :
      IsClosed {p : (Fin 2 → ℝ) × ℝ |
        Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) + p.1 0 ≤ p.2} :=
    isClosed_le hcont_left continuous_snd
  have hrewrite :
      epigraph (S := (Set.univ : Set (Fin 2 → ℝ))) gauge =
        {p : (Fin 2 → ℝ) × ℝ |
          Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) + p.1 0 ≤ p.2} := by
    ext p
    constructor
    · intro hp
      have hle :
          gauge p.1 ≤ (p.2 : EReal) :=
        (mem_epigraph_univ_iff (f := gauge) (x := p.1) (μ := p.2)).1 hp
      have hle' :
          (Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) + p.1 0 : ℝ) ≤ p.2 := by
        exact (EReal.coe_le_coe_iff).1 (by simpa [gauge] using hle)
      simpa using hle'
    · intro hp
      have hleE :
          gauge p.1 ≤ (p.2 : EReal) := by
        have hleE' :
            ((Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) + p.1 0 : ℝ) : EReal) ≤
              (p.2 : EReal) := by
          exact (EReal.coe_le_coe_iff).2 hp
        simpa [gauge] using hleE'
      exact
        (mem_epigraph_univ_iff (f := gauge) (x := p.1) (μ := p.2)).2 hleE
  simpa [hrewrite] using hclosed

/-- The Euclidean norm plus the first coordinate is a gauge with closed epigraph. -/
theorem isGauge_isClosed :
    IsGauge gauge ∧
      IsClosed (epigraph (S := (Set.univ : Set (Fin 2 → ℝ))) gauge) := by
  refine ⟨?_, ?_⟩
  · refine ⟨convexFunctionOn, nonneg,
      smul, ?_⟩
    simp [gauge]
  · exact isClosed_epigraph

/-- The planar polar formula is half of `xStar 1 ^ 2 / xStar 0 + xStar 0` when
`xStar 0 > 0`, zero at the origin, and `⊤` elsewhere. -/
@[expose] noncomputable def polarFormula (xStar : Fin 2 → ℝ) : EReal :=
  if 0 < xStar 0 then
    ((1 / 2 : ℝ) * (((xStar 1) ^ 2) / (xStar 0) + xStar 0) : ℝ)
  else if xStar 0 = 0 ∧ xStar 1 = 0 then
    (0 : EReal)
  else
    ⊤

/-- Bound `sqrt(t^2 + b^2) - t` by `b^2 / (2t)` for `t > 0`. -/
private lemma sqrt_sq_add_sub_le (t b : ℝ) (ht : 0 < t) :
    Real.sqrt (t ^ 2 + b ^ 2) - t ≤ b ^ 2 / (2 * t) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have hdenom_pos : 0 < Real.sqrt (t ^ 2 + b ^ 2) + t := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_nonneg _
    linarith
  have hdenom_ne : Real.sqrt (t ^ 2 + b ^ 2) + t ≠ 0 := by linarith
  have hmul :
      (Real.sqrt (t ^ 2 + b ^ 2) - t) * (Real.sqrt (t ^ 2 + b ^ 2) + t) = b ^ 2 := by
    have hs : (Real.sqrt (t ^ 2 + b ^ 2)) ^ 2 = t ^ 2 + b ^ 2 := by
      have hnonneg : 0 ≤ t ^ 2 + b ^ 2 := by nlinarith
      simpa using (Real.sq_sqrt hnonneg)
    calc
      (Real.sqrt (t ^ 2 + b ^ 2) - t) * (Real.sqrt (t ^ 2 + b ^ 2) + t) =
          (Real.sqrt (t ^ 2 + b ^ 2)) ^ 2 - t ^ 2 := by
            ring
      _ = (t ^ 2 + b ^ 2) - t ^ 2 := by simp [hs]
      _ = b ^ 2 := by ring
  have hfrac :
      Real.sqrt (t ^ 2 + b ^ 2) - t =
        b ^ 2 / (Real.sqrt (t ^ 2 + b ^ 2) + t) := by
    calc
      Real.sqrt (t ^ 2 + b ^ 2) - t =
          ((Real.sqrt (t ^ 2 + b ^ 2) - t) * (Real.sqrt (t ^ 2 + b ^ 2) + t)) /
            (Real.sqrt (t ^ 2 + b ^ 2) + t) := by
          field_simp [hdenom_ne]
      _ = b ^ 2 / (Real.sqrt (t ^ 2 + b ^ 2) + t) := by
          simp [hmul]
  have hsqrt_ge : t ≤ Real.sqrt (t ^ 2 + b ^ 2) := by
    have htsq : t ^ 2 ≤ t ^ 2 + b ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt htsq
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg ht0] using h
  have hdenom_ge : 2 * t ≤ Real.sqrt (t ^ 2 + b ^ 2) + t := by linarith
  have hb2_nonneg : 0 ≤ b ^ 2 := by nlinarith
  have hfrac_le :
      b ^ 2 / (Real.sqrt (t ^ 2 + b ^ 2) + t) ≤ b ^ 2 / (2 * t) :=
    div_le_div_of_nonneg_left hb2_nonneg (by nlinarith [ht]) hdenom_ge
  simpa [hfrac] using hfrac_le

/-- If `xStar 0 < 0`, the polar gauge of `gauge` is `⊤`. -/
private lemma polar_eq_top_of_first_neg (xStar : Fin 2 → ℝ)
    (hx : xStar 0 < 0) : polarGauge gauge xStar = ⊤ := by
  classical
  let M : Set EReal :=
    {μ : EReal | 0 ≤ μ ∧ ∀ x : Fin 2 → ℝ,
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * gauge x}
  have hMempty : M = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro μ hμ
    have hineq := hμ.2 (![(-1), 0])
    have hdot : (![(-1), 0] ⬝ᵥ xStar : ℝ) = -xStar 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hk : gauge (![(-1), 0]) = (0 : EReal) := by
      norm_num [gauge, pow_two]
    have hpos : (0 : ℝ) < -xStar 0 := by linarith
    have hposE : (0 : EReal) < ((-xStar 0 : ℝ) : EReal) := by
      exact_mod_cast hpos
    have hineq' : ((-xStar 0 : ℝ) : EReal) ≤ (0 : EReal) := by
      simpa [hdot, hk] using hineq
    exact (not_lt_of_ge hineq') hposE
  have hEq : sInf M = (⊤ : EReal) := by
    simp [hMempty]
  unfold polarGauge
  simpa [M] using hEq

/-- If `xStar 0 = 0` and `xStar 1 ≠ 0`, the polar gauge is `⊤`. -/
private lemma polar_eq_top_of_first_zero_second_ne_zero
    (xStar : Fin 2 → ℝ) (hx0 : xStar 0 = 0) (hx1 : xStar 1 ≠ 0) :
    polarGauge gauge xStar = ⊤ := by
  classical
  let M : Set EReal :=
    {μ : EReal | 0 ≤ μ ∧ ∀ x : Fin 2 → ℝ,
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * gauge x}
  have hMsubset : M ⊆ {⊤} := by
    intro μ hμ
    by_cases hμtop : μ = ⊤
    · simp [hμtop]
    · exfalso
      have hμbot : μ ≠ (⊥ : EReal) := by
        intro hbot
        have h0le : (0 : EReal) ≤ μ := hμ.1
        simp [hbot] at h0le
      set a : ℝ := μ.toReal
      have hμ_eq : μ = (a : EReal) := by
        simpa [a] using (EReal.coe_toReal (x := μ) hμtop hμbot).symm
      have ha_nonneg : 0 ≤ a := EReal.toReal_nonneg hμ.1
      set t : ℝ := a + 1
      have ht_pos : 0 < t := by linarith
      let x : Fin 2 → ℝ := ![-t, xStar 1]
      have hdot : (x ⬝ᵥ xStar : ℝ) = (xStar 1) ^ 2 := by
        simp [x, dotProduct, Fin.sum_univ_two, hx0, pow_two]
      have hkx :
          gauge x =
            ((Real.sqrt (t ^ 2 + (xStar 1) ^ 2) + (-t) : ℝ) : EReal) := by
        simp [gauge, x, pow_two]
      have hineq := hμ.2 x
      have hineq' :
          ((xStar 1) ^ 2 : EReal) ≤
            ((a * (Real.sqrt (t ^ 2 + (xStar 1) ^ 2) + (-t)) : ℝ) : EReal) := by
        simpa [hdot, hμ_eq, hkx, EReal.coe_mul] using hineq
      have hineq_real :
          (xStar 1) ^ 2 ≤ a * (Real.sqrt (t ^ 2 + (xStar 1) ^ 2) - t) := by
        have hineq_real' := (EReal.coe_le_coe_iff).1 hineq'
        simpa [pow_two, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hineq_real'
      have hsqrt_le :
          Real.sqrt (t ^ 2 + (xStar 1) ^ 2) - t ≤ (xStar 1) ^ 2 / (2 * t) :=
        sqrt_sq_add_sub_le t (xStar 1) ht_pos
      have hle_mul :
          a * (Real.sqrt (t ^ 2 + (xStar 1) ^ 2) - t) ≤
            a * ((xStar 1) ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_left hsqrt_le ha_nonneg
      have hb2_pos : 0 < (xStar 1) ^ 2 := by
        exact sq_pos_of_ne_zero hx1
      have hratio_lt : a / (2 * t) < 1 := by
        have ht_pos' : 0 < 2 * t := by nlinarith [ht_pos]
        have hnum : a < 2 * t := by
          simp [t] at *
          linarith
        exact (div_lt_iff₀ ht_pos').2 (by simpa using hnum)
      have hmul_lt : a * ((xStar 1) ^ 2 / (2 * t)) < (xStar 1) ^ 2 := by
        have hmul_lt' :
            (a / (2 * t)) * (xStar 1) ^ 2 < 1 * (xStar 1) ^ 2 :=
          mul_lt_mul_of_pos_right hratio_lt hb2_pos
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul_lt'
      have hlt : a * (Real.sqrt (t ^ 2 + (xStar 1) ^ 2) - t) < (xStar 1) ^ 2 :=
        lt_of_le_of_lt hle_mul hmul_lt
      exact (not_le_of_gt hlt) hineq_real
  have htop_le : (⊤ : EReal) ≤ sInf M := by
    have hle := sInf_le_sInf hMsubset
    simpa using hle
  have hEq : sInf M = ⊤ := (top_le_iff).1 htop_le
  unfold polarGauge
  simpa [M] using hEq

/-- Feasible multiplier for the polar gauge when `xStar 0 > 0`. -/
private lemma polar_multiplier_feasible (xStar : Fin 2 → ℝ)
    (hpos : 0 < xStar 0) :
    let μ0 : ℝ := (1 / 2) * ((xStar 1) ^ 2 / (xStar 0) + xStar 0)
    (0 : EReal) ≤ (μ0 : EReal) ∧
      ∀ x : Fin 2 → ℝ,
        ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (μ0 : EReal) * gauge x := by
  classical
  intro μ0
  set a : ℝ := xStar 0 with ha
  set b : ℝ := xStar 1 with hb
  have ha_pos : 0 < a := by simpa [ha] using hpos
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hμ0_nonneg : 0 ≤ μ0 := by
    have hb2_nonneg : 0 ≤ b ^ 2 := by nlinarith
    have hdiv_nonneg : 0 ≤ b ^ 2 / a := by
      exact div_nonneg hb2_nonneg ha_nonneg
    have hsum_nonneg : 0 ≤ b ^ 2 / a + a := by nlinarith
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    exact mul_nonneg hhalf_nonneg hsum_nonneg
  refine ⟨?_, ?_⟩
  · exact_mod_cast hμ0_nonneg
  · intro x
    let y0 : ℝ := (a ^ 2 - b ^ 2) / (2 * a)
    let y : Fin 2 → ℝ := ![y0, b]
    have hsum : μ0 + y0 = a := by
      have ha_ne : a ≠ 0 := by linarith
      simp [μ0, y0, ha.symm, hb.symm]
      field_simp [ha_ne]
      ring_nf
    have hμ0_sq : μ0 ^ 2 = y0 ^ 2 + b ^ 2 := by
      have ha_ne : a ≠ 0 := by linarith
      simp [μ0, y0, ha.symm, hb.symm]
      field_simp [ha_ne]
      ring_nf
    have hμ0_sqrt : Real.sqrt (y0 ^ 2 + b ^ 2) = μ0 := by
      have hy_nonneg : 0 ≤ y0 ^ 2 + b ^ 2 := by nlinarith
      have hμ0_sq' : y0 ^ 2 + b ^ 2 = μ0 ^ 2 := by
        nlinarith [hμ0_sq]
      exact (Real.sqrt_eq_iff_eq_sq hy_nonneg hμ0_nonneg).2 hμ0_sq'
    have hcs :
        (x ⬝ᵥ y : ℝ) ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) * μ0 := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2)) x y
      calc
        (x ⬝ᵥ y : ℝ) ≤ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) *
            Real.sqrt (y0 ^ 2 + b ^ 2) := by
          simpa [dotProduct, Fin.sum_univ_two, y] using h
        _ = _ := by rw [hμ0_sqrt]
    have hdot_decomp :
        (x ⬝ᵥ xStar : ℝ) = μ0 * x 0 + (x ⬝ᵥ y : ℝ) := by
      calc
        (x ⬝ᵥ xStar : ℝ) = x 0 * a + x 1 * b := by
          simp [dotProduct, Fin.sum_univ_two, ha.symm, hb.symm]
        _ = a * x 0 + b * x 1 := by ring
        _ = (μ0 + y0) * x 0 + b * x 1 := by
          simp [hsum]
        _ = μ0 * x 0 + (y0 * x 0 + b * x 1) := by ring
        _ = μ0 * x 0 + (x 0 * y0 + x 1 * b) := by ring
        _ = μ0 * x 0 + (x ⬝ᵥ y : ℝ) := by
          simp [dotProduct, Fin.sum_univ_two, y]
    have hineq_real :
        (x ⬝ᵥ xStar : ℝ) ≤
          μ0 * x 0 + μ0 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
      have h := add_le_add_left hcs (μ0 * x 0)
      simpa [hdot_decomp, mul_comm, mul_left_comm, mul_assoc] using h
    have hineq_real' :
        (x ⬝ᵥ xStar : ℝ) ≤
          μ0 * (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0) := by
      calc
        (x ⬝ᵥ xStar : ℝ) ≤ μ0 * x 0 + μ0 * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) :=
          hineq_real
        _ = μ0 * (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0) := by ring
    have hineqE :
        ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
          ((μ0 * (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0) : ℝ) : EReal) := by
      exact_mod_cast hineq_real'
    simpa [gauge, EReal.coe_mul] using hineqE

/-- A point that attains the polar inequality when `xStar 0 > 0`. -/
private lemma polar_multiplier_attained (xStar : Fin 2 → ℝ)
    (hpos : 0 < xStar 0) :
    let t : ℝ := xStar 1 / xStar 0
    let x : Fin 2 → ℝ := ![(1 - t ^ 2) / 2, t]
    gauge x = (1 : EReal) ∧
      (x ⬝ᵥ xStar : ℝ) = (1 / 2) * ((xStar 1) ^ 2 / (xStar 0) + xStar 0) := by
  classical
  intro t x
  set a : ℝ := xStar 0 with ha
  set b : ℝ := xStar 1 with hb
  have ha_ne : a ≠ 0 := by linarith
  have hxsq :
      (x 0) ^ 2 + (x 1) ^ 2 = ((1 + t ^ 2) ^ 2) / 4 := by
    simp [x, pow_two]
    ring
  have hsqrt :
      Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) = (1 + t ^ 2) / 2 := by
    have hnonneg : 0 ≤ (1 + t ^ 2) / 2 := by nlinarith
    have hxsq' : (x 0) ^ 2 + (x 1) ^ 2 = ((1 + t ^ 2) / 2) ^ 2 := by
      calc
        (x 0) ^ 2 + (x 1) ^ 2 = ((1 + t ^ 2) ^ 2) / 4 := hxsq
        _ = ((1 + t ^ 2) / 2) ^ 2 := by ring
    exact (Real.sqrt_eq_iff_eq_sq (by nlinarith) hnonneg).2 hxsq'
  have hgauge : gauge x = (1 : EReal) := by
    have hsum : (1 + t ^ 2) / 2 + (1 - t ^ 2) / 2 = (1 : ℝ) := by ring
    have hx0 : x 0 = (1 - t ^ 2) / 2 := by simp [x]
    calc
      gauge x =
          ((Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + x 0 : ℝ) : EReal) := by
            simp [gauge]
      _ = (((1 + t ^ 2) / 2 + x 0 : ℝ) : EReal) := by
            simp [hsqrt]
      _ = (((1 + t ^ 2) / 2 + (1 - t ^ 2) / 2 : ℝ) : EReal) := by
            simp [hx0]
      _ = (1 : EReal) := by
            simp [hsum]
  have hdot :
      (x ⬝ᵥ xStar : ℝ) = (1 / 2) * (b ^ 2 / a + a) := by
    calc
      (x ⬝ᵥ xStar : ℝ) = ((1 - t ^ 2) / 2) * a + t * b := by
        simp [x, dotProduct, Fin.sum_univ_two, ha.symm, hb.symm]
      _ = (1 / 2) * (b ^ 2 / a + a) := by
        simp [t, ha.symm, hb.symm]
        field_simp [ha_ne]
        ring_nf
  refine ⟨hgauge, ?_⟩
  simpa [ha.symm, hb.symm] using hdot

/-- Compute the polar gauge value for `xStar 0 > 0`. -/
private lemma polar_eq_of_first_pos (xStar : Fin 2 → ℝ)
    (hpos : 0 < xStar 0) :
    polarGauge gauge xStar =
      ((1 / 2) * ((xStar 1) ^ 2 / (xStar 0) + xStar 0) : ℝ) := by
  classical
  set μ0 : ℝ := (1 / 2) * ((xStar 1) ^ 2 / (xStar 0) + xStar 0)
  have hμ0_feasible :
      (0 : EReal) ≤ (μ0 : EReal) ∧
        ∀ x : Fin 2 → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (μ0 : EReal) * gauge x := by
    simpa [μ0] using
      (polar_multiplier_feasible (xStar := xStar) hpos)
  have hμ0_mem :
      (μ0 : EReal) ∈
        {μ : EReal | 0 ≤ μ ∧ ∀ x : Fin 2 → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * gauge x} := by
    exact hμ0_feasible
  have hle : polarGauge gauge xStar ≤ (μ0 : EReal) := by
    unfold polarGauge
    exact sInf_le hμ0_mem
  have hge : (μ0 : EReal) ≤ polarGauge gauge xStar := by
    unfold polarGauge
    refine le_sInf ?_
    intro μ hμ
    set t : ℝ := xStar 1 / xStar 0
    set x : Fin 2 → ℝ := ![(1 - t ^ 2) / 2, t]
    have hwit :
        gauge x = (1 : EReal) ∧
          (x ⬝ᵥ xStar : ℝ) = μ0 := by
      simpa [μ0, t, x] using
        (polar_multiplier_attained (xStar := xStar) hpos)
    have hineq := hμ.2 x
    have hineq' : ((μ0 : ℝ) : EReal) ≤ μ := by
      simpa [hwit.1, hwit.2, EReal.coe_mul] using hineq
    simpa using hineq'
  have hEq : polarGauge gauge xStar = (μ0 : EReal) :=
    le_antisymm hle hge
  simpa [μ0] using hEq

/-- The polar gauge of the Euclidean norm plus the first coordinate equals
the piecewise function `polarFormula`. -/
theorem polarGauge_eq :
    polarGauge gauge = polarFormula := by
  funext xStar
  by_cases hpos : 0 < xStar 0
  · have hmu := polar_eq_of_first_pos (xStar := xStar) hpos
    simp [polarFormula, hpos, hmu]
  · by_cases hzero : xStar 0 = 0 ∧ xStar 1 = 0
    · have hzero' : xStar = 0 := by
        funext i
        fin_cases i
        · simp [hzero.1]
        · simp [hzero.2]
      have hpol : polarGauge gauge xStar = 0 := by
        simpa [hzero'] using (polarGauge_zero gauge)
      simp [polarFormula, hzero, hpol]
    · by_cases hneg : xStar 0 < 0
      · have htop := polar_eq_top_of_first_neg xStar hneg
        simp [polarFormula, hpos, hzero, htop]
      · have hx0_le : xStar 0 ≤ 0 := le_of_not_gt hpos
        have hx0_ge : 0 ≤ xStar 0 := le_of_not_gt hneg
        have hx0 : xStar 0 = 0 := by linarith
        have hx1 : xStar 1 ≠ 0 := by
          intro hx1
          exact hzero ⟨hx0, hx1⟩
        have htop :=
          polar_eq_top_of_first_zero_second_ne_zero xStar hx0 hx1
        simp [polarFormula, hx0, hx1, htop]

/-- Evaluate `gauge` on `![1,0]` and its negation. -/
private lemma gauge_eval_first_axis :
    gauge (![1, 0]) = (2 : EReal) ∧
      gauge (-![1, 0]) = (0 : EReal) := by
  constructor
  ·
    norm_num [gauge, pow_two]
    norm_cast
  ·
    norm_num [gauge, pow_two]

/-- The gauge takes different values at the two opposite first-axis unit vectors. -/
theorem gauge_not_even :
    ¬ (∀ x : Fin 2 → ℝ, gauge (-x) = gauge x) := by
  intro h
  have hspec := h (![1, 0])
  rcases gauge_eval_first_axis with ⟨hpos, hneg⟩
  have hneg' : gauge (![(-1), 0]) = (0 : EReal) := by
    simpa using hneg
  have hspec' : gauge (![(-1), 0]) = gauge (![1, 0]) := by
    simpa using hspec
  have hcontr : (0 : EReal) = (2 : EReal) := by
    calc
      (0 : EReal) = gauge (![(-1), 0]) := by
        exact hneg'.symm
      _ = gauge (![1, 0]) := hspec'
      _ = (2 : EReal) := by
        exact hpos
  have hne : (0 : EReal) ≠ (2 : EReal) := by
    norm_cast
  exact hne hcontr

/-- Evaluate `polarFormula` on `![1,0]` and its negation. -/
private lemma polarFormula_eval_first_axis :
    polarFormula (![1, 0]) = ((1 / 2 : ℝ) : EReal) ∧
      polarFormula (-![1, 0]) = (⊤ : EReal) := by
  have hpos : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hnotpos : ¬ (0 : ℝ) < (-1 : ℝ) := by linarith
  constructor
  · simp [polarFormula, hpos, pow_two]
  · simp [polarFormula, hnotpos]

/-- The polar formula takes different values at the two opposite first-axis unit vectors. -/
theorem polarFormula_not_even :
    ¬ (∀ xStar : Fin 2 → ℝ,
        polarFormula (-xStar) = polarFormula xStar) := by
  intro h
  have hspec := h (![1, 0])
  rcases polarFormula_eval_first_axis with ⟨hposval, hnegval⟩
  have hnegval' : polarFormula (![(-1), 0]) = (⊤ : EReal) := by
    simpa using hnegval
  have hspec' :
      polarFormula (![(-1), 0]) =
        polarFormula (![1, 0]) := by
    simpa using hspec
  have hcontr : (⊤ : EReal) = ((1 / 2 : ℝ) : EReal) := by
    calc
      (⊤ : EReal) = polarFormula (![(-1), 0]) := by
        exact hnegval'.symm
      _ = polarFormula (![1, 0]) := hspec'
      _ = ((1 / 2 : ℝ) : EReal) := by
        exact hposval
  exact (EReal.top_ne_coe (1 / 2)) hcontr

end NormAddFirst
