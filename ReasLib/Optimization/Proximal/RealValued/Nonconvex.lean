/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module
public import ReasLib.Optimization.Proximal.RealValued.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proximal estimates for nonconvex real-valued functions

If `x` is proximal to `y`, the displacement `y - x` belongs to the
Fréchet subdifferential of the objective at `x`. Combining a proximal
comparison for one term with a quadratic upper model for another gives a
descent estimate for their sum.

The module also proves convergence of objective values in two settings.
One uses a bound on the scaled displacement of proximal centers. The other
uses lower semicontinuity and convergence of both minimizers and centers.
-/

public section
open Set Filter Topology InnerProductSpace

/-- Proximal minimizers give Frechet supports for an arbitrary real objective.
Neither convexity nor completeness is needed for this necessary condition. -/
theorem sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x y : E}
    (h : x ∈ prox[f.toEReal] y) : y-x ∈ innerProductFrechetSubdifferentialAt f x := by
  have hm := ((mem_prox_toEReal_iff f y x).mp h).isLocalMin (by simp)
  have hd : HasFDerivAt (fun z : E => ‖z-y‖^2/2) (toDualMap ℝ E (x-y)) x := by
    have hs := (((hasFDerivAt_id x).sub_const y).norm_sq).const_smul (1/2 : ℝ)
    convert! hs using 1
    · funext z
      simp only [Pi.smul_apply, smul_eq_mul, id_eq]
      ring
    · ext w
      simp [toDualMap_apply_apply]
  have hz : (0 : StrongDual ℝ E) ∈ frechetSubdifferentialAt
      (f+(fun z => ‖z-y‖^2/2)) x := hm.zero_mem_frechetSubdifferentialAt
  have hr := hd.mem_frechetSubdifferentialAt_add_iff.mp hz
  change toDualMap ℝ E (y-x) ∈ frechetSubdifferentialAt f x
  simpa only [zero_sub, ←map_neg, neg_sub] using hr

/-- A proximal comparison and one quadratic upper model give nonconvex descent.
The nonsmooth objective need not be convex or continuous, and the descent
coefficient may be negative. No completeness assumption is required. -/
theorem proximal_descent_of_quadratic_upper_model
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {x xNext v : E} {t L : ℝ} (ht : 0 < t)
    (hprox : xNext ∈ prox[(t • g).toEReal] (x - t • v))
    (hmodel : f xNext ≤ f x + inner ℝ v (xNext - x) + L / 2 * ‖xNext - x‖ ^ 2) :
    f xNext + g xNext ≤ f x + g x - (1 / t - L) / 2 * ‖xNext - x‖ ^ 2 := by
  have hp := (mem_prox_toEReal_iff (t • g) (x-t • v) xNext).mp hprox
  have hcomp := hp (mem_univ x)
  dsimp only [Pi.smul_apply, smul_eq_mul] at hcomp
  change t * g xNext + ‖xNext - (x - t • v)‖ ^ 2 / 2 ≤
    t * g x + ‖x - (x - t • v)‖ ^ 2 / 2 at hcomp
  rw [show x - (x - t • v) = t • v by abel,
    show xNext - (x - t • v) = (xNext-x) + t • v by abel,
    norm_add_sq_real, real_inner_smul_right] at hcomp
  have hstep : t * (g xNext + ‖xNext-x‖ ^ 2 / (2*t) + inner ℝ (xNext-x) v) ≤
      t * g x := by
    have he : t * (‖xNext-x‖ ^ 2 / (2*t)) = ‖xNext-x‖ ^ 2 / 2 := by
      field_simp
    nlinarith [hcomp]
  have hs := (mul_le_mul_iff_of_pos_left ht).mp hstep
  rw [real_inner_comm] at hs
  have he : (1 / t - L) / 2 * ‖xNext-x‖ ^ 2 =
      ‖xNext-x‖ ^ 2 / (2*t) - L/2 * ‖xNext-x‖ ^ 2 := by ring
  rw [he]
  linarith

/-- A scaled proximal comparison transports values when the normalized centre displacement
is bounded. The steps and centres need not converge. -/
theorem tendsto_value_of_eventually_mem_prox_of_scaled_center_bound
    {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {f : E → ℝ}
    {x a : ι → E} {t : ι → ℝ} {xStar : E} {M : ℝ}
    (hf : LowerSemicontinuousAt f xStar) (hx : Tendsto x l (𝓝 xStar))
    (ht : ∀ᶠ n in l, 0 < t n)
    (ha : ∀ᶠ n in l, ‖xStar-a n‖ ≤ M*t n)
    (hp : ∀ᶠ n in l, x n ∈ prox[(t n • f).toEReal] (a n)) :
    Tendsto (fun n => f (x n)) l (𝓝 (f xStar)) := by
  have hu : ∀ᶠ n in l, f (x n) ≤ f xStar+M*‖x n-xStar‖ := by
    filter_upwards [ht,ha,hp] with n htn han hpn
    have hc := ((mem_prox_toEReal_iff (t n • f) (a n) (x n)).mp hpn) (mem_univ xStar)
    change t n*f (x n)+‖x n-a n‖^2/2 ≤ t n*f xStar+‖xStar-a n‖^2/2 at hc
    have htri : ‖xStar-a n‖-‖x n-a n‖ ≤ ‖x n-xStar‖ := by
      have h : ‖xStar-a n‖ ≤ ‖xStar-x n‖+‖x n-a n‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (xStar-x n) (x n-a n)
      rw [norm_sub_rev xStar (x n)] at h
      linarith
    have hm := mul_le_mul_of_nonneg_left htri (norm_nonneg (xStar-a n))
    have hm₂ := mul_le_mul_of_nonneg_right han (norm_nonneg (x n-xStar))
    have hh : t n*(f (x n)-f xStar) ≤ t n*(M*‖x n-xStar‖) := by
      nlinarith [sq_nonneg (‖xStar-a n‖-‖x n-a n‖)]
    have hv := (mul_le_mul_iff_of_pos_left htn).mp hh
    linarith
  have hq : Tendsto (fun n => M*‖x n-xStar‖) l (𝓝 0) := by
    simpa using ((hx.sub_const xStar).norm).const_mul M
  apply (nhds_basis_Ioo_pos (f xStar)).tendsto_right_iff.mpr
  intro ε hε
  have hlo : ∀ᶠ n in l, f xStar-ε < f (x n) := hx (hf (f xStar-ε) (by linarith))
  have hhi : ∀ᶠ n in l, M*‖x n-xStar‖ < ε := hq.eventually (eventually_lt_nhds hε)
  filter_upwards [hlo,hu,hhi] with n hn hu hq
  exact ⟨hn,by linarith⟩

/-- Along convergent proximal minimizers and centres, lower semicontinuity
forces convergence of the objective values. Only a normed additive group
and an eventually valid proximal relation are needed. -/
theorem tendsto_value_of_eventually_mem_prox
    {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {f : E → ℝ} {x a : ι → E} {xStar aStar : E} {t : ℝ}
    (ht : 0 < t) (hf : LowerSemicontinuousAt f xStar)
    (hx : Tendsto x l (𝓝 xStar)) (ha : Tendsto a l (𝓝 aStar))
    (hp : ∀ᶠ n in l, x n ∈ prox[(t • f).toEReal] (a n)) :
    Tendsto (fun n => f (x n)) l (𝓝 (f xStar)) := by
  have hnorm : Tendsto (fun n => ‖xStar-a n‖) l (𝓝 ‖xStar-aStar‖) :=
    (tendsto_const_nhds.sub ha).norm
  have hb := hnorm.eventually (eventually_lt_nhds (lt_add_one _))
  apply tendsto_value_of_eventually_mem_prox_of_scaled_center_bound hf hx
    (Eventually.of_forall (fun _ => ht)) (M := (‖xStar-aStar‖+1)/t) ?_ hp
  filter_upwards [hb] with n hn
  rw [div_mul_cancel₀ _ ht.ne']
  exact hn.le
