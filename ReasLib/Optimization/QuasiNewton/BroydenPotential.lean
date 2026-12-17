/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Nonlinear Programming, §5.4.7.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace and log determinant estimates for restricted Broyden updates

Write p = sᵀ B s, d = sᵀ y, r = p/d. In a fixed scaling set
z = ‖Bs‖²/p, v = ‖y‖²/d, w = ‖Bs - r y‖²/p.
The trace and determinant formulas give
ΔΦ ≤ v - z + θw + log r.
The first estimate below uses only bounded v and θ < 1. The local
estimate uses near-orthogonality of y and Bs - r y in the scaling
given by the limiting Hessian.
-/

public section

namespace QuasiNewton.Broyden

noncomputable section

@[expose] def defect (r : ℝ) := r - 1 - Real.log r

@[expose] def loss (θ r w : ℝ) := defect r / 2 + (1 - θ) / 2 * w

variable {r θ w z v u δ η : ℝ}

theorem sqrt_sub_one_sq_le (hr : 0 < r) :
    (Real.sqrt r - 1) ^ 2 ≤ defect r := by
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr)
  rw [Real.log_sqrt hr.le] at hl
  unfold defect
  nlinarith only [hl, Real.sq_sqrt hr.le]

theorem defect_nonneg (hr : 0 < r) : 0 ≤ defect r :=
  (sq_nonneg _).trans (sqrt_sub_one_sq_le hr)

theorem ratio_upper (hr : 0 < r) : r ≤ 2 * defect r + 2 := by
  nlinarith only [sqrt_sub_one_sq_le hr, Real.sq_sqrt hr.le, sq_nonneg (Real.sqrt r - 2)]

theorem loss_nonneg (hθ : θ < 1) (hr : 0 < r) (hw : 0 ≤ w) : 0 ≤ loss θ r w :=
  add_nonneg (div_nonneg (defect_nonneg hr) (by norm_num)) (mul_nonneg (by linarith) hw)

theorem young {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ 4 * a * b) (hδ : 0 < δ) : c ≤ δ * a + b / δ := by
  have hs : c ^ 2 ≤ (δ * a + b / δ) ^ 2 := by
    refine hc.trans ?_
    have : (δ * a + b / δ) ^ 2 - 4 * a * b = (δ * a - b / δ) ^ 2 := by
      field_simp
      ring
    linarith only [this, sq_nonneg (δ * a - b / δ)]
  exact le_of_sq_le_sq hs (by positivity)

/-- If the potential fails to fall by one, the secant direction has
a uniformly bounded angle quotient z/r. -/
theorem global_bound (hθ : 0 ≤ θ) (hθ' : θ < 1) {V : ℝ} (hV : 0 < V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r v z w : ℝ}, 0 < r → 0 ≤ v → v ≤ V → 0 ≤ z →
      (w - z - r * v) ^ 2 ≤ 4 * z * (r * v) →
      (-1 ≤ v - z + θ * w + Real.log r) → z ≤ K * r := by
  let d := (1 - θ) / 2
  have hd : 0 < d := by unfold d; linarith
  let l := Real.exp (-V)
  have hl : 0 < l := Real.exp_pos _
  refine ⟨(V + V / d + 1 / l) / d, by positivity, ?_⟩
  intro r v z w hr hv hv' hz hcross hstep
  have hc := young hz (mul_nonneg hr.le hv) hcross hd
  have hlr := Real.log_le_sub_one_of_pos (div_pos hr hl)
  rw [Real.log_div hr.ne' hl.ne', show Real.log l = -V by exact Real.log_exp _] at hlr
  have hrv : r * v ≤ r * V := mul_le_mul_of_nonneg_left hv' hr.le
  have hw : θ * w ≤ θ * z + d * z + r * V + r * V / d := by
    calc
      _ ≤ θ * (z + (r * v + (d * z + r * v / d))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hc]) hθ
      _ = θ * z + θ * (r * v + (d * z + r * v / d)) := by ring
      _ ≤ θ * z + 1 * (r * v + (d * z + r * v / d)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hθ'.le (by positivity))
      _ ≤ _ := by linarith only [hrv, div_le_div_of_nonneg_right hrv hd.le]
  have he : z * d ≤ (V + V / d + 1 / l) * r := by
    have hid : (V + V / d + 1 / l) * r = r * V + r * V / d + r / l := by ring
    rw [hid]
    have hdz : d * z = (z - θ * z) / 2 := by unfold d; ring
    linarith only [hstep, hlr, hw, hv', hdz]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hd).mpr he

/-- A perturbative bound valid near the solution. The two small errors
are the scaled secant norm error and the cross term in the trace formula. -/
theorem local_bound (hθ : 0 ≤ θ) (hθ' : θ < 1) (hr : 0 < r) (hw : 0 ≤ w)
    (hη : 0 ≤ η) (hsmall : η ≤ 1 / 8) (hv : |v - 1| ≤ η)
    (hcross : (z - w - r * v) ^ 2 ≤ 4 * w * ((1 - θ) / 2 * (r * η))) :
    v - z + θ * w + Real.log r ≤ 5 * η - loss θ r w ∧
      (loss θ r w ≤ 1 / 8 → z ≤ (3 + 2 / (1 - θ)) * r) := by
  let d := (1 - θ) / 2
  have hd : 0 < d := by unfold d; linarith
  have hx : |z - w - r * v| ≤ d * w + r * η := by
    have h := young hw (mul_nonneg hd.le (mul_nonneg hr.le hη))
      (c := |z - w - r * v|) (by rwa [sq_abs]) hd
    rwa [mul_div_cancel_left₀ _ hd.ne'] at h
  have hl : loss θ r w = defect r / 2 + d * w := rfl
  have hdw : d * w = (w - θ * w) / 2 := by unfold d; ring
  obtain ⟨hlx,hux⟩ := abs_le.mp hx
  obtain ⟨hlv,huv⟩ := abs_le.mp hv
  constructor
  · have he : 2 * (r * η) ≤ defect r / 2 + 4 * η := by
      nlinarith only [mul_le_mul_of_nonneg_right (ratio_upper hr) hη,
        mul_le_mul_of_nonneg_right hsmall (defect_nonneg hr)]
    have hd' : defect r = r - 1 - Real.log r := rfl
    linarith only [hl, hdw, hlx, huv, he, hd', mul_le_mul_of_nonneg_left hlv hr.le]
  · intro hgood
    have hr' : 1 / 4 ≤ r := by
      have hsq : (Real.sqrt r - 1) ^ 2 ≤ 1 / 4 := by
        linarith only [sqrt_sub_one_sq_le hr, hgood, hl, mul_nonneg hd.le hw]
      have hrt : 1 / 2 ≤ Real.sqrt r := by
        nlinarith only [hsq, sq_nonneg (Real.sqrt r - 1 / 2)]
      nlinarith only [hrt, Real.sq_sqrt hr.le]
    have hw' : 2 * w ≤ 2 / (1 - θ) * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - θ)]
      linarith only [hr', hdw, hl, hgood, defect_nonneg hr]
    rw [add_mul]
    linarith only [hw, hw', hux, hdw, mul_nonneg hθ hw, mul_le_mul_of_nonneg_left huv hr.le,
      mul_le_mul_of_nonneg_left hsmall hr.le, hr]

end

end QuasiNewton.Broyden
