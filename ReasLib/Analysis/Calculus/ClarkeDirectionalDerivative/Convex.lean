/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
public import ReasLib.Analysis.Convex.DirectionalDerivative.Right
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clarke directional derivatives of convex functions

For a real-valued convex function on the whole space that is locally Lipschitz
at the point of interest, the real Clarke directional derivative equals the
right derivative of the function along the ray. It also equals the two-sided
line derivative in any direction where that derivative exists.
-/

public section

open Filter Set
open scoped ClarkeDirectionalDerivative Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a convex ray derivative is strictly below a cutoff
`b`, then every sufficiently small positive fixed-base secant quotient along that ray is also at
most `b`. -/
private lemma eventually_secantQuotient_le_of_lt_oneSidedDirectionalDeriv
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    {b : ℝ}
    (hb : oneSidedDirectionalDeriv f x d < b) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → s ≤ ρ → (f (x + s • d) - f x) / s ≤ b := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • d)
  have hderiv :
      HasDerivWithinAt g (oneSidedDirectionalDeriv f x d) (Set.Ici 0) 0 :=
    convex_hasOneSidedDirectionalDerivAt_along_ray f x d h_convex
  have hslope :
      Filter.Tendsto (slope g 0) (nhdsWithin (0 : ℝ) (Set.Ici 0 \ ({0} : Set ℝ)))
        (nhds (oneSidedDirectionalDeriv f x d)) :=
    (hasDerivWithinAt_iff_tendsto_slope).1 hderiv
  have hlt :
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (f (x + s • d) - f x) / s < b := by
    -- The right derivative controls nearby positive secant slopes.
    have hlt' :
        ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ici 0 \ ({0} : Set ℝ)), slope g 0 s < b :=
      hslope.eventually (Iio_mem_nhds hb)
    simpa [g, slope_def_field] using hlt'
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hlt with ⟨u, hu, hu_sub⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨r, hr_pos, hr_sub⟩
  refine ⟨r / 2, by linarith, ?_⟩
  intro s hs hs_le
  have hs_mem_ball : s ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.le] using show s < r by linarith
  have hs_mem_u : s ∈ u := hr_sub hs_mem_ball
  have hs_lt : (f (x + s • d) - f x) / s < b := hu_sub ⟨hs_mem_u, hs⟩
  exact hs_lt.le

/-- On a common closed-ball Lipschitz neighborhood, a moving
base secant quotient is bounded by the fixed-base secant quotient plus the error
`2 K δ` once `dist y x ≤ δ s`. -/
private lemma secantQuotient_le_fixedBase_add_of_closedBallLipschitz
    (f : X → ℝ)
    (x y d : X)
    (K : NNReal)
    {eps s δ : ℝ}
    (hs : 0 < s)
    (hK : LipschitzOnWith K f (Metric.closedBall x eps))
    (hy : y ∈ Metric.closedBall x eps)
    (hy_step : y + s • d ∈ Metric.closedBall x eps)
    (hx_step : x + s • d ∈ Metric.closedBall x eps)
    (hδ : dist y x ≤ δ * s) :
    (f (y + s • d) - f y) / s ≤
      (f (x + s • d) - f x) / s + 2 * (K : ℝ) * δ := by
  have hε_nonneg : 0 ≤ eps := by
    exact le_trans dist_nonneg (Metric.mem_closedBall.mp hy)
  have hx : x ∈ Metric.closedBall x eps := by
    exact Metric.mem_closedBall.2 (by simpa using hε_nonneg)
  have hstep_le :
      f (y + s • d) ≤ f (x + s • d) + (K : ℝ) * dist y x :=
    by
      simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        hK.le_add_mul hy_step hx_step
  have hbase_le :
      f x ≤ f y + (K : ℝ) * dist y x := by
    simpa [dist_comm] using hK.le_add_mul hx hy
  have hnum :
      f (y + s • d) - f y ≤
        f (x + s • d) - f x + 2 * (K : ℝ) * dist y x := by
    linarith
  have hnum' :
      f (y + s • d) - f y ≤
        f (x + s • d) - f x + 2 * (K : ℝ) * δ * s := by
    have hdist :
        2 * (K : ℝ) * dist y x ≤ 2 * (K : ℝ) * δ * s := by
      have hmul :
          (2 * (K : ℝ)) * dist y x ≤ (2 * (K : ℝ)) * (δ * s) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    linarith
  -- Multiply the target inequality by the positive common denominator `s`.
  have hmul :
      f (y + s • d) - f y ≤
        s * ((f (x + s • d) - f x) / s + 2 * (K : ℝ) * δ) := by
    calc
      f (y + s • d) - f y ≤ f (x + s • d) - f x + 2 * (K : ℝ) * δ * s := hnum'
      _ = s * ((f (x + s • d) - f x) / s + 2 * (K : ℝ) * δ) := by
        symm
        field_simp [hs.ne']
  exact (div_le_iff₀ hs).2 (by simpa [mul_comm] using hmul)

/-- If `b` is strictly above the convex one-sided directional
derivative, then every sufficiently small Clarke quotient is at most `b`. The bound is uniform on a small closed
product ball about `(x, 0)` for positive times. -/
private lemma clarkeQuotient_eventually_le_of_lt_rightDeriv
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (K : NNReal)
    {eps b : ℝ}
    (hε : 0 < eps)
    (hK : LipschitzOnWith K f (Metric.closedBall x eps))
    (hb : oneSidedDirectionalDeriv f x d < b) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {p : X × ℝ}, p ∈ Metric.closedBall ((x : X), (0 : ℝ)) ρ → 0 < p.2 →
        (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal) ≤ (b : EReal) := by
  obtain ⟨c, hltc, hcb⟩ := exists_between hb
  let δ : ℝ := (b - c) / (4 * ((K : ℝ) + 1))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_bound : c + 2 * (K : ℝ) * δ < b := by
    have hscale_pos : 0 < 4 * ((K : ℝ) + 1) := by positivity
    have hscaled :
        (4 * ((K : ℝ) + 1)) * (c + 2 * (K : ℝ) * δ) <
          (4 * ((K : ℝ) + 1)) * b := by
      dsimp [δ]
      field_simp [hscale_pos.ne']
      nlinarith [hcb, K.2]
    exact (lt_of_mul_lt_mul_left hscaled hscale_pos.le)
  obtain ⟨ρ0, hρ0_pos, hρ0⟩ :=
    eventually_secantQuotient_le_of_lt_oneSidedDirectionalDeriv f x d h_convex hltc
  let s0 : ℝ := min ρ0 (eps / (δ + ‖d‖ + 1))
  have hs0_pos : 0 < s0 := by
    dsimp [s0]
    positivity
  have hs0_le_ρ0 : s0 ≤ ρ0 := min_le_left _ _
  have hs0_le_eps : s0 ≤ eps / (δ + ‖d‖ + 1) := min_le_right _ _
  have hfixed :
      (f (x + s0 • d) - f x) / s0 ≤ c :=
    hρ0 s0 hs0_pos hs0_le_ρ0
  let ρ : ℝ := min s0 (δ * s0)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    positivity
  refine ⟨ρ, hρ_pos, ?_⟩
  intro p hp_ball hp2
  have hp_coords :
      dist p.1 x ≤ ρ ∧ |p.2| ≤ ρ := by
    simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff] using hp_ball
  have hp_dist : dist p.1 x ≤ ρ := hp_coords.1
  have hp_time_abs : |p.2| ≤ ρ := hp_coords.2
  have hp_time_le_ρ : p.2 ≤ ρ := by
    simpa [abs_of_pos hp2] using hp_time_abs
  have hp_time_le_s0 : p.2 ≤ s0 := by
    exact le_trans hp_time_le_ρ (min_le_left _ _)
  have hp_dist_scaled : dist p.1 x ≤ δ * s0 := by
    calc
      dist p.1 x ≤ ρ := hp_dist
      _ ≤ δ * s0 := min_le_right _ _
  have hden_pos : 0 < δ + ‖d‖ + 1 := by positivity
  have hstep_norm :
      s0 * (δ + ‖d‖) ≤ eps := by
    have hδnorm_le : δ + ‖d‖ ≤ δ + ‖d‖ + 1 := by linarith
    calc
      s0 * (δ + ‖d‖) ≤ s0 * (δ + ‖d‖ + 1) := by
        gcongr
      _ ≤ (eps / (δ + ‖d‖ + 1)) * (δ + ‖d‖ + 1) := by
        gcongr
      _ = eps := by
        field_simp [hden_pos.ne']
  have hy_mem : p.1 ∈ Metric.closedBall x eps := by
    have hρ_le_s0 : ρ ≤ s0 := min_le_left _ _
    have hρ_le_eps : ρ ≤ eps := by
      have hdiv_le_eps : eps / (δ + ‖d‖ + 1) ≤ eps := by
        have hden_ge_one : 1 ≤ δ + ‖d‖ + 1 := by
          nlinarith [hδ_pos, norm_nonneg d]
        calc
          eps / (δ + ‖d‖ + 1) ≤ eps / 1 := by
            gcongr
          _ = eps := by ring
      calc
        ρ ≤ s0 := hρ_le_s0
        _ ≤ eps / (δ + ‖d‖ + 1) := hs0_le_eps
        _ ≤ eps := hdiv_le_eps
    exact (Metric.mem_closedBall.2 (le_trans hp_dist hρ_le_eps))
  have hx_step_mem : x + s0 • d ∈ Metric.closedBall x eps := by
    -- The common frozen endpoint stays in the same Lipschitz ball.
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    have hnorm_only : s0 * ‖d‖ ≤ s0 * (δ + ‖d‖) := by
      nlinarith [hs0_pos.le, hδ_nonneg, norm_nonneg d]
    refine Metric.mem_closedBall.2 ?_
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hs0_pos.le, mul_comm, mul_left_comm,
      mul_assoc] using le_trans hnorm_only hstep_norm
  have hstep_mem :
      ∀ {t : ℝ}, 0 ≤ t → t ≤ s0 → p.1 + t • d ∈ Metric.closedBall x eps := by
    intro t ht_nonneg ht_le
    -- The base-point and step-size bounds combine by the triangle inequality.
    have ht_term :
        dist (p.1 + t • d) x ≤ dist p.1 x + t * ‖d‖ := by
      calc
        dist (p.1 + t • d) x ≤ dist (p.1 + t • d) p.1 + dist p.1 x := dist_triangle _ _ _
        _ = t * ‖d‖ + dist p.1 x := by
          simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, norm_smul,
            Real.norm_of_nonneg ht_nonneg]
        _ = dist p.1 x + t * ‖d‖ := by ring
    have ht_scaled :
        dist p.1 x + t * ‖d‖ ≤ s0 * (δ + ‖d‖) := by
      have htt : t * ‖d‖ ≤ s0 * ‖d‖ := by
        gcongr
      have hbase : dist p.1 x ≤ δ * s0 := hp_dist_scaled
      nlinarith [hbase, htt, ht_nonneg, hs0_pos.le, norm_nonneg d, show 0 ≤ δ by linarith]
    exact Metric.mem_closedBall.2 (le_trans ht_term (le_trans ht_scaled hstep_norm))
  have hp_step_mem : p.1 + p.2 • d ∈ Metric.closedBall x eps :=
    hstep_mem hp2.le hp_time_le_s0
  have hs0_step_mem : p.1 + s0 • d ∈ Metric.closedBall x eps :=
    hstep_mem hs0_pos.le le_rfl
  have hmono :
      (f (p.1 + p.2 • d) - f p.1) / p.2 ≤ (f (p.1 + s0 • d) - f p.1) / s0 := by
    -- Convexity lets us move every smaller positive time up to the common endpoint `s0`.
    exact
      convex_secantQuotient_monotone_along_ray f p.1 d h_convex hp2 hs0_pos hp_time_le_s0
  have hcompare :
      (f (p.1 + s0 • d) - f p.1) / s0 ≤
        (f (x + s0 • d) - f x) / s0 + 2 * (K : ℝ) * δ :=
    secantQuotient_le_fixedBase_add_of_closedBallLipschitz f x p.1 d K hs0_pos hK hy_mem
      hs0_step_mem hx_step_mem hp_dist_scaled
  have hreal :
      (f (p.1 + p.2 • d) - f p.1) / p.2 ≤ b := by
    have hstrict :
        (f (p.1 + p.2 • d) - f p.1) / p.2 < b := by
      calc
      (f (p.1 + p.2 • d) - f p.1) / p.2 ≤ (f (p.1 + s0 • d) - f p.1) / s0 := hmono
      _ ≤ (f (x + s0 • d) - f x) / s0 + 2 * (K : ℝ) * δ := hcompare
      _ ≤ c + 2 * (K : ℝ) * δ := by gcongr
      _ < b := hδ_bound
    exact hstrict.le
  exact_mod_cast hreal

/-- A convex function that is Lipschitz on some closed ball
around `x` has Clarke directional derivative bounded above by the convex one-sided directional
derivative. -/
private lemma clarkeDerivReal_le_rightDeriv_of_closedBallLipschitz
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    {K : NNReal}
    (hK : ∃ eps : ℝ, 0 < eps ∧ LipschitzOnWith K f (Metric.closedBall x eps)) :
    clarkeDirectionalDerivReal f x d ≤ oneSidedDirectionalDeriv f x d := by
  have h_local : LocallyLipschitzAt f x := locallyLipschitzAt_of_closedBall hK
  rcases hK with ⟨eps, hε, hLip⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let b : ℝ := oneSidedDirectionalDeriv f x d + η
  have hb : oneSidedDirectionalDeriv f x d < b := by
    dsimp [b]
    linarith
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    clarkeQuotient_eventually_le_of_lt_rightDeriv
      f x d h_convex K hε hLip hb
  let l : Filter (X × ℝ) :=
    nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d)
  let q : X × ℝ → EReal :=
    fun p ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)
  have hl_ne : l.NeBot := wholeSpaceClarkePairFilter_neBot x d
  have h_event :
      ∀ᶠ p in l, q p ≤ (b : EReal) := by
    -- The frozen-endpoint estimate is uniform on a small closed product ball.
    filter_upwards
        [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds ((x : X), (0 : ℝ)) hρ_pos),
          self_mem_nhdsWithin] with p hp_ball hp_dom
    have hp2 : 0 < p.2 := (mem_clarkeDirectionalDerivWithinDomain.mp hp_dom).2.1
    exact hρ hp_ball hp2
  have h_cobdd : l.IsCoboundedUnder (· ≤ ·) q :=
    Filter.isCoboundedUnder_le_of_le l fun _ ↦ bot_le
  have h_limsup : Filter.limsup q l ≤ (b : EReal) :=
    Filter.limsup_le_of_le h_cobdd h_event
  have h_ereal :
      ((clarkeDirectionalDerivReal f x d : ℝ) : EReal) ≤ (b : EReal) := by
    -- Rewrite the Clarke owner as the limsup of the quotient field we just bounded.
    rw [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d h_local,
      clarkeDirectionalDeriv_eq_limsup]
    simpa [l, q] using h_limsup
  have h_real : clarkeDirectionalDerivReal f x d ≤ b := by
    exact_mod_cast h_ereal
  simpa [b] using h_real

/-- For a real-valued convex function on the whole space that is locally Lipschitz at `x`,
the real-valued Clarke directional derivative equals the right directional derivative in every
direction `d`. -/
theorem clarkeDirectionalDerivReal_eq_oneSided_of_convexOn
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_lipschitz : LocallyLipschitzAt f x) :
    clarkeDirectionalDerivReal f x d = oneSidedDirectionalDeriv f x d := by
  have h_oneSided :
      HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d :=
    convex_hasOneSidedDirectionalDerivAt_along_ray f x d h_convex
  have h_dirWithin :
      HasDirectionalDerivWithinAt Set.univ f (oneSidedDirectionalDeriv f x d) ⟨x, by simp⟩ d :=
    hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt.mpr h_oneSided
  have h_upperDini :
      upperDiniDirectionalDerivWithin Set.univ f ⟨x, by simp⟩ d =
        ((oneSidedDirectionalDeriv f x d : ℝ) : EReal) := by
    -- The convex ray derivative identifies the upper Dini derivative along the constant base path.
    simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using
      upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt h_dirWithin
  have h_localWithin : LocallyLipschitzWithinAt Set.univ f ⟨x, by simp⟩ := by
    rcases locallyLipschitzAt_iff.mp h_lipschitz with ⟨ε, hε, K, hK⟩
    -- Reuse the closed-ball Lipschitz witness as a whole-space within-neighborhood witness.
    refine ⟨K, Metric.closedBall x ε, ?_, hK⟩
    simpa using (Metric.closedBall_mem_nhds x hε)
  have h_forward :
      oneSidedDirectionalDeriv f x d ≤ clarkeDirectionalDerivReal f x d := by
    have h_forward_ereal :
        ((oneSidedDirectionalDeriv f x d : ℝ) : EReal) ≤
          clarkeDirectionalDerivWithin Set.univ f ⟨x, by simp⟩ d := by
      calc
        ((oneSidedDirectionalDeriv f x d : ℝ) : EReal) =
            upperDiniDirectionalDerivWithin Set.univ f ⟨x, by simp⟩ d := by
              rw [h_upperDini]
        _ ≤ clarkeDirectionalDerivWithin Set.univ f ⟨x, by simp⟩ d :=
          upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin h_localWithin
    have h_forward_ereal' :
        ((oneSidedDirectionalDeriv f x d : ℝ) : EReal) ≤
          ((clarkeDirectionalDerivReal f x d : ℝ) : EReal) := by
      have hcoe :
          ((clarkeDirectionalDerivReal f x d : ℝ) : EReal) = fᵒ(x; d) :=
        coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d h_lipschitz
      simpa [clarkeDirectionalDeriv,
        hcoe] using h_forward_ereal
    exact_mod_cast h_forward_ereal'
  have h_reverse :
      clarkeDirectionalDerivReal f x d ≤ oneSidedDirectionalDeriv f x d := by
    rcases locallyLipschitzAt_iff.mp h_lipschitz with ⟨ε, hε, K, hK⟩
    -- Compare the smaller convex secants at a common positive time, then use the
    -- Lipschitz bound to move the base point.
    exact
      clarkeDerivReal_le_rightDeriv_of_closedBallLipschitz
        f x d h_convex ⟨ε, hε, hK⟩
  exact le_antisymm h_reverse h_forward

/-- For a whole-space convex function locally Lipschitz at `x`, the real Clarke directional
derivative agrees with the two-sided line derivative in any direction where the latter exists. -/
theorem clarkeDirectionalDerivReal_eq_lineDeriv_of_convexOn
    {f : X → ℝ} {x d : X}
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_local : LocallyLipschitzAt f x)
    (hline : HasLineDerivAt ℝ f (lineDeriv ℝ f x d) x d) :
    clarkeDirectionalDerivReal f x d = lineDeriv ℝ f x d :=
  (clarkeDirectionalDerivReal_eq_oneSided_of_convexOn f x d h_convex h_local).trans
    hline.oneSidedDirectionalDeriv_eq
