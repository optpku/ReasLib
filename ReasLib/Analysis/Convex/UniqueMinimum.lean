/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Convex minimizers and differentiability of suprema of affine functions

A unique minimum on a locally closed convex set gives a uniform linear
growth estimate outside every neighborhood of the minimizer. This suffices
to differentiate a supremum of affine functions without compactness of
the full index set or a continuous choice of maximizers.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f : E → ℝ} {x : E}

/-- A strict minimum of a continuous convex function gives a positive
lower bound on all secant slopes starting at the minimum with length
at least `ε`. Only a compact neighborhood in the feasible set is needed. -/
theorem ConvexOn.linear_growth_away_from_minimum [ProperSpace E]
    (hf : ConvexOn ℝ S f) (hcont : ContinuousOn f S)
    (hS : IsLocallyClosed S) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, y ≠ x → f x < f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ε ≤ ‖y - x‖ → c * ‖y - x‖ ≤ f y - f x := by
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := hS
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds
    (show x ∈ U from (show x ∈ U ∩ Z by rwa [← hUZ]).1))
  let r := min ε (R / 2)
  have hr : 0 < r := lt_min hε (half_pos hR)
  have hrε : r ≤ ε := min_le_left _ _
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hsub : Metric.sphere x r ∩ Z ⊆ S := by
    rintro z ⟨hz, hzZ⟩
    rw [hUZ]
    exact ⟨hball (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt hrR)), hzZ⟩
  obtain ⟨a, ha, hlow⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Metric.sphere x r ∩ Z, a ≤ f z - f x := by
    by_cases hne : (Metric.sphere x r ∩ Z).Nonempty
    · obtain ⟨w, hw, hm⟩ := ((isCompact_sphere x r).inter_right hZ).exists_isMinOn hne
        (hcont.mono hsub)
      have hwx : w ≠ x := by
        intro he
        have hh := Metric.mem_sphere.mp hw.1
        rw [he, dist_self] at hh
        exact hr.ne hh
      exact ⟨f w - f x, sub_pos.mpr (hmin w (hsub hw) hwx),
        fun _ hz => sub_le_sub (hm hz) le_rfl⟩
    · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  refine ⟨a / r, div_pos ha hr, ?_⟩
  intro y hy hyε
  have hlen := hrε.trans hyε
  have hpos := hr.trans_le hlen
  let t := r / ‖y - x‖
  have ht : 0 < t := div_pos hr hpos
  have ht1 : t ≤ 1 := (div_le_one hpos).2 hlen
  have hsum : (1 - t) + t = 1 := sub_add_cancel _ _
  let z := (1 - t) • x + t • y
  have hz : z ∈ S := hf.1 hx hy (sub_nonneg.mpr ht1) ht.le hsum
  have hsp : z ∈ Metric.sphere x r := by
    rw [Metric.mem_sphere, dist_eq_norm, show z - x = t • (y - x) by dsimp [z]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hpos.ne']
  have hl := hlow z ⟨hsp, (show z ∈ U ∩ Z by rwa [← hUZ]).2⟩
  have hcv : f z ≤ (1 - t) * f x + t * f y := hf.2 hx hy (sub_nonneg.mpr ht1) ht.le hsum
  have he : a ≤ t * (f y - f x) := by linarith
  rw [show t = r / ‖y - x‖ from rfl, div_mul_eq_mul_div, le_div_iff₀ hpos] at he
  rwa [div_mul_eq_mul_div, div_le_iff₀ hr, mul_comm (f y - f x)]

/-- Differentiating a shifted supremum of affine functions at a single
dual point. It suffices to have a unique maximizer on a locally closed
convex superset `S` of the index set `D`, attained inside `D`. -/
theorem ConvexOn.hasFDerivAt_shifted_sup_of_unique [ProperSpace E]
    (hf : ConvexOn ℝ S f) (hcont : ContinuousOn f S)
    (hS : IsLocallyClosed S) {D : Set E} (hD : D ⊆ S)
    {s : E →L[ℝ] ℝ} (hx : x ∈ D)
    (hmax : ∀ y ∈ S, y ≠ x → s y - f y < s x - f x) (x₀ : E) :
    HasFDerivAt (fun t : E →L[ℝ] ℝ =>
      -t x₀ + f x₀ + sSup ((fun y : E => t y - f y) '' D))
      (ContinuousLinearMap.apply ℝ ℝ (x - x₀)) s := by
  have hm : ∀ y ∈ S, s y - f y ≤ s x - f x := by
    intro y hy
    by_cases hyx : y = x
    · exact le_of_eq (by rw [hyx])
    · exact (hmax y hy hyx).le
  have hsup : sSup ((fun y : E => s y - f y) '' D) = s x - f x := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hm y (hD hy)⟩
  have hcv : ConvexOn ℝ S (fun y => f y - s y) :=
    hf.sub (s.toLinearMap.concaveOn hf.1)
  have hstrict : ∀ y ∈ S, y ≠ x → f x - s x < f y - s y := by
    intro y hy hyx
    linarith only [hmax y hy hyx]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨c, hc, hfar⟩ := hcv.linear_growth_away_from_minimum
    (hcont.sub s.continuous.continuousOn) hS (hD hx) hstrict hε
  filter_upwards [Metric.ball_mem_nhds (0 : E →L[ℝ] ℝ) hc] with g hg
  have hgc : ‖g‖ ≤ c := by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hg).le
  have hbound : (s + g) x - f x + ε * ‖g‖ ∈
      upperBounds ((fun y : E => (s + g) y - f y) '' D) := by
    rintro _ ⟨y, hy, rfl⟩
    have hlin : g y - g x ≤ ‖g‖ * ‖y - x‖ :=
      (map_sub g y x) ▸ (show g (y - x) ≤ ‖g‖ * ‖y - x‖ from
        (le_abs_self _).trans (by simpa using g.le_opNorm (y - x)))
    simp only [ContinuousLinearMap.add_apply]
    rcases le_total ‖y - x‖ ε with h | h
    · linarith only [hm y (hD hy), hlin, mul_le_mul_of_nonneg_left h (norm_nonneg g)]
    · linarith only [hfar y (hD hy) h, hlin, mul_le_mul_of_nonneg_right hgc (norm_nonneg (y - x)),
        mul_nonneg hε.le (norm_nonneg g)]
  have hne : (s + g) x - f x ∈ (fun y : E => (s + g) y - f y) '' D := ⟨x, hx, rfl⟩
  have hlo := le_csSup ⟨_, hbound⟩ hne
  have hhi := csSup_le (Set.nonempty_of_mem hne) hbound
  change ‖-(s + g) x₀ + f x₀ + sSup ((fun y : E => (s + g) y - f y) '' D) -
    (-s x₀ + f x₀ + sSup ((fun y : E => s y - f y) '' D)) - g (x - x₀)‖ ≤ ε * ‖g‖
  rw [hsup, Real.norm_eq_abs, abs_le, map_sub]
  simp only [ContinuousLinearMap.add_apply] at hlo hhi ⊢
  constructor <;> linarith only [hlo, hhi, mul_nonneg hε.le (norm_nonneg g)]
