/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential cone and logarithmic barrier

The positive-scale part of the exponential cone is defined by
`τ > 0` and `τ exp (x / τ) ≤ y`. Its interior and the interior
of its closure both correspond to strict inequality. The logarithmic
barrier uses the slack `τ log (y / τ) - x` together with `y` and
`τ`. It is continuous on the interior and tends to positive infinity
along interior sequences converging to a boundary point of the closure.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ExponentialCone

/-- The exponential cone consists of the triples `((x, y), τ)` with
`y ≥ τ * exp (x / τ)` and `τ > 0`. -/
def domain : Set ((ℝ × ℝ) × ℝ)
  | ((x, y), τ) => y ≥ τ * Real.exp (x / τ) ∧ 0 < τ

/-- A triple `((x, y), τ)` belongs to `domain` exactly when
`y ≥ τ * exp (x / τ)` and `τ > 0`. -/
theorem mem_domain_iff (x y τ : ℝ) :
    ((x, y), τ) ∈ domain ↔
      y ≥ τ * Real.exp (x / τ) ∧ 0 < τ :=
  Iff.rfl

/-- The exponential-cone barrier is the logarithmic barrier
`-log (τ log (y / τ) - x) - log y - log τ`. -/
def barrier : ((ℝ × ℝ) × ℝ) → ℝ
  | ((x, y), τ) => -Real.log (τ * Real.log (y / τ) - x) - Real.log y - Real.log τ

/-- Evaluating `barrier` at `((x, y), τ)` gives the formula
`-log (τ log (y / τ) - x) - log y - log τ`. -/
theorem barrier_apply (x y τ : ℝ) :
    barrier ((x, y), τ) =
      -Real.log (τ * Real.log (y / τ) - x) - Real.log y - Real.log τ :=
  rfl
/-- The scalar exponential-cone slack
`y - τ * exp (x / τ)`. -/
private def slack : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun p ↦ p.1.2 - p.2 * Real.exp (p.1.1 / p.2)

/-- The logarithmic slack
`τ * log (y / τ) - x` appearing in `barrier`. -/
private def logSlack : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun p ↦ p.2 * Real.log (p.1.2 / p.2) - p.1.1

-- Proof sketch: away from `τ = 0`, the scalar slack is assembled from continuous coordinate
-- projections, division, exponentiation, multiplication, and subtraction.
/-- The scalar exponential-cone slack is continuous at every point
with nonzero `τ`. -/
private lemma continuousAt_slack
    {z : ((ℝ × ℝ) × ℝ)} (hzτ : z.2 ≠ 0) :
    ContinuousAt slack z := by
  have hx : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.1) z :=
    continuous_fst.fst.continuousAt
  have hy : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.2) z :=
    continuous_fst.snd.continuousAt
  have hτ : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.2) z :=
    continuous_snd.continuousAt
  exact hy.sub (hτ.mul ((Real.continuous_exp.continuousAt).comp (hx.div hτ hzτ)))

/-- The logarithmic barrier slack
`τ * log (y / τ) - x` is continuous at points with `τ > 0` and `y > 0`. -/
private lemma continuousAt_logSlack
    {z : ((ℝ × ℝ) × ℝ)} (hτ : 0 < z.2) (hy : 0 < z.1.2) :
    ContinuousAt logSlack z := by
  have hx : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.1) z :=
    continuous_fst.fst.continuousAt
  have hyCont : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.2) z :=
    continuous_fst.snd.continuousAt
  have hτCont : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.2) z :=
    continuous_snd.continuousAt
  have hdiv : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.2 / p.2) z := by
    exact hyCont.div hτCont hτ.ne'
  have hlog : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ Real.log (p.1.2 / p.2)) z := by
    exact hdiv.log (div_ne_zero hy.ne' hτ.ne')
  exact (hτCont.mul hlog).sub hx

-- Proof sketch: if a closure point has `τ > 0` but negative slack, continuity gives a whole
-- neighborhood with `τ > 0` and negative slack, which is disjoint from `domain`.
/-- Any closure point of `domain` with positive `τ` still
satisfies the nonnegative scalar slack inequality. -/
private lemma slack_nonneg_of_mem_closure
    {z : ((ℝ × ℝ) × ℝ)}
    (hz : z ∈ closure domain) (hτ : 0 < z.2) :
    0 ≤ slack z := by
  by_contra hneg
  have hcont : ContinuousAt slack z :=
    continuousAt_slack hτ.ne'
  have hslack : slack ⁻¹' Set.Iio 0 ∈ 𝓝 z := by
    exact hcont.preimage_mem_nhds (Iio_mem_nhds (lt_of_not_ge hneg))
  have hτmem : Prod.snd ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 z := by
    exact continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ)
  have hneigh : domainᶜ ∈ 𝓝 z := by
    refine mem_of_superset (inter_mem hτmem hslack) ?_
    intro p hp hpcone
    have hineq := (mem_domain_iff p.1.1 p.1.2 p.2).1 hpcone
    have hslack_nonneg : 0 ≤ slack p := by
      dsimp [slack]
      linarith [hineq.1]
    exact (not_lt_of_ge hslack_nonneg) hp.2
  simpa using (mem_closure_iff_nhds.1 hz) domainᶜ hneigh

/-- Any closure point of `domain` with positive `τ` still
satisfies the nonnegative logarithmic slack inequality `0 ≤ τ * log (y / τ) - x`. -/
private lemma logSlack_nonneg_of_mem_closure
    {z : ((ℝ × ℝ) × ℝ)}
    (hz : z ∈ closure domain) (hτ : 0 < z.2) :
    0 ≤ logSlack z := by
  have hslack_nonneg : 0 ≤ slack z :=
    slack_nonneg_of_mem_closure hz hτ
  have hy : 0 < z.1.2 := by
    have hpos : 0 < z.2 * Real.exp (z.1.1 / z.2) := by
      exact mul_pos hτ (Real.exp_pos _)
    dsimp [slack] at hslack_nonneg
    linarith
  by_contra hneg
  have hlt : z.2 * Real.log (z.1.2 / z.2) < z.1.1 := by
    dsimp [logSlack] at hneg
    linarith
  have hratio : Real.log (z.1.2 / z.2) < z.1.1 / z.2 := by
    exact (lt_div_iff₀ hτ).2 <| by simpa [mul_comm] using hlt
  have hdiv : z.1.2 / z.2 < Real.exp (z.1.1 / z.2) := by
    exact (Real.log_lt_iff_lt_exp (div_pos hy hτ)).1 hratio
  have hy_lt : z.1.2 < z.2 * Real.exp (z.1.1 / z.2) := by
    simpa [mul_comm] using (div_lt_iff₀ hτ).1 hdiv
  dsimp [slack] at hslack_nonneg
  linarith

-- Proof sketch: strict positivity of `τ` and of the scalar slack gives neighborhoods on which
-- both inequalities persist, and that neighborhood already lies inside `domain`.
/-- The strict scalar inequalities place a point in
`interior domain`. -/
private lemma mem_interior_of_strict
    {x y τ : ℝ} (hτ : 0 < τ) (hslack : τ * Real.exp (x / τ) < y) :
    ((x, y), τ) ∈ interior domain := by
  rw [mem_interior_iff_mem_nhds]
  have hτmem : Prod.snd ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 ((x, y), τ) := by
    exact continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ)
  have hcont : ContinuousAt slack ((x, y), τ) :=
    continuousAt_slack hτ.ne'
  have hslackmem : slack ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 ((x, y), τ) := by
    have hpos : 0 < slack ((x, y), τ) := by
      dsimp [slack]
      linarith
    exact hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
  refine mem_of_superset (inter_mem hτmem hslackmem) ?_
  intro p hp
  rw [mem_domain_iff]
  constructor
  · have hslack_pos : 0 < slack p := hp.2
    dsimp [slack] at hslack_pos
    linarith
  · exact hp.1

-- Proof sketch: the strict scalar inequalities define an open neighborhood already contained in
-- `domain`, so they certainly lie in `interior (closure domain)`.
/-- The strict scalar inequalities also place a point in
`interior (closure domain)`. -/
private lemma mem_interior_closure_of_strict
    {x y τ : ℝ} (hτ : 0 < τ) (hslack : τ * Real.exp (x / τ) < y) :
    ((x, y), τ) ∈ interior (closure domain) :=
  interior_mono subset_closure (mem_interior_of_strict hτ hslack)

-- Proof sketch: an interior point of `closure domain` must have `τ > 0`, because the
-- closure is contained in `{τ ≥ 0}`. The slack cannot be zero: shifting `y` slightly downward
-- gives nearby points with negative slack and positive `τ`, hence outside the closure. Therefore
-- the slack is strictly positive, which is exactly the strict exponential-cone inequality.
/-- The intrinsic interior of `closure domain` is exactly the
strict scalar exponential-cone region. -/
theorem mem_interior_closure_iff
    (x y τ : ℝ) :
    ((x, y), τ) ∈ interior (closure domain) ↔
      0 < τ ∧ τ * Real.exp (x / τ) < y := by
  constructor
  · intro hz
    have hsubset : closure domain ⊆ Prod.snd ⁻¹' (Set.Ici (0 : ℝ)) := by
      refine closure_minimal ?_ ?_
      · intro p hp
        exact le_of_lt ((mem_domain_iff p.1.1 p.1.2 p.2).1 hp).2
      · simpa using (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).preimage continuous_snd
    have hτmem : ((x, y), τ) ∈ Prod.snd ⁻¹' Set.Ioi (0 : ℝ) := by
      have hz' : ((x, y), τ) ∈ interior (Prod.snd ⁻¹' (Set.Ici (0 : ℝ))) :=
        interior_mono hsubset hz
      rw [← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Ici] at hz'
      exact hz'
    have hnonneg : 0 ≤ slack ((x, y), τ) :=
      slack_nonneg_of_mem_closure (interior_subset hz) hτmem
    have hne : 0 ≠ slack ((x, y), τ) := by
      intro hzero
      let f : ℝ → ((ℝ × ℝ) × ℝ) := fun r ↦ ((x, y + r), τ)
      have hclosure_zero : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
        simp [closure_Iio]
      have hfcont : ContinuousAt f 0 := by
        have hy : Continuous fun r : ℝ ↦ y + r := continuous_const.add continuous_id
        have hxy : Continuous fun r : ℝ ↦ (x, y + r) := continuous_const.prodMk hy
        have hf : Continuous f := by
          simpa [f] using hxy.prodMk continuous_const
        exact hf.continuousAt
      have hzcomp : ((x, y), τ) ∈ closure (f '' Set.Iio (0 : ℝ)) := by
        have hfwithin : ContinuousWithinAt f (Set.Iio (0 : ℝ)) 0 := hfcont.continuousWithinAt
        simp [f] at hfwithin ⊢
        simpa using hfwithin.mem_closure_image hclosure_zero
      have himage : f '' Set.Iio (0 : ℝ) ⊆ (closure domain)ᶜ := by
        intro p hp
        rcases hp with ⟨r, hr, rfl⟩
        have hpnot : ¬ (((x, y + r), τ) ∈ closure domain) := by
          intro hpcl
          have hslack_nonneg : 0 ≤ slack (((x, y + r), τ)) :=
            slack_nonneg_of_mem_closure hpcl hτmem
          have hzero' : slack ((x, y), τ) = 0 := by
            simpa using hzero.symm
          have hslack_r : slack (((x, y + r), τ)) = r := by
            dsimp [slack]
            have hbase : y - τ * Real.exp (x / τ) = 0 := by
              simpa [slack] using hzero'
            linarith
          have hlt : slack (((x, y + r), τ)) < 0 := by
            simpa [hslack_r] using hr
          exact (not_lt_of_ge hslack_nonneg) hlt
        simpa using hpnot
      have hzcomp' : ((x, y), τ) ∈ closure ((closure domain)ᶜ) :=
        closure_mono himage hzcomp
      have hinside : closure domain ∈ 𝓝 ((x, y), τ) := by
        exact mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset
      have : (closure domain ∩ (closure domain)ᶜ).Nonempty :=
        (mem_closure_iff_nhds.1 hzcomp') (closure domain) hinside
      simp at this
    have hpos : 0 < slack ((x, y), τ) :=
      lt_of_le_of_ne hnonneg hne
    refine ⟨hτmem, ?_⟩
    dsimp [slack] at hpos
    linarith
  · rintro ⟨hτ, hslack⟩
    exact mem_interior_closure_of_strict hτ hslack

-- Proof sketch: `interior domain` sits inside `interior (closure domain)`, and
-- the latter has just been identified with the strict scalar inequalities. The reverse direction
-- uses the same strict neighborhood as above directly inside `domain`.
/-- `interior domain` is exactly the strict scalar
exponential-cone region. -/
theorem mem_interior_iff
    (x y τ : ℝ) :
    ((x, y), τ) ∈ interior domain ↔
      0 < τ ∧ τ * Real.exp (x / τ) < y := by
  constructor
  · intro hz
    exact (mem_interior_closure_iff x y τ).1
      (interior_mono subset_closure hz)
  · rintro ⟨hτ, hslack⟩
    exact mem_interior_of_strict hτ hslack

/-- The scalar exponential-cone barrier is continuous on the strict
interior of the exponential cone. -/
theorem continuousOn_barrier_interior :
    ContinuousOn barrier (interior domain) := by
  intro z hz
  rcases z with ⟨⟨x, y⟩, τ⟩
  rcases (mem_interior_iff x y τ).1 hz with ⟨hτ, hslack⟩
  have hy : 0 < y := by
    -- Strict exponential-cone slack forces the logarithm argument `y` to stay positive.
    exact lt_trans (mul_pos hτ (Real.exp_pos (x / τ))) hslack
  have hy_div : 0 < y / τ := div_pos hy hτ
  have hdiv : Real.exp (x / τ) < y / τ := by
    -- Divide the strict slack inequality by the positive scalar `τ`.
    exact (lt_div_iff₀ hτ).2 (by simpa [mul_comm] using hslack)
  have hlog : x / τ < Real.log (y / τ) := (Real.lt_log_iff_exp_lt hy_div).2 hdiv
  have harg : 0 < τ * Real.log (y / τ) - x := by
    -- Transport the strict logarithmic inequality back to the barrier slack.
    have hxlt : x < τ * Real.log (y / τ) := by
      simpa [mul_comm] using (div_lt_iff₀ hτ).1 hlog
    linarith
  let xArg : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ p.1.1
  let yArg : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ p.1.2
  let τArg : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ p.2
  let divArg : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ yArg p / τArg p
  let slackArg : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ τArg p * Real.log (divArg p) - xArg p
  let barrierExpr : ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦
    -Real.log (slackArg p) - Real.log (yArg p) - Real.log (τArg p)
  have hx : ContinuousAt xArg ((x, y), τ) := by
    simpa [xArg] using (continuous_fst.fst.continuousAt : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.1) ((x, y), τ))
  have hyCont : ContinuousAt yArg ((x, y), τ) := by
    simpa [yArg] using (continuous_fst.snd.continuousAt : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.1.2) ((x, y), τ))
  have hτCont : ContinuousAt τArg ((x, y), τ) := by
    simpa [τArg] using (continuous_snd.continuousAt : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ p.2) ((x, y), τ))
  have hdivCont : ContinuousAt divArg ((x, y), τ) := by
    exact hyCont.div hτCont hτ.ne'
  have hlogAt : ContinuousAt Real.log (divArg ((x, y), τ)) := by
    simpa [divArg, yArg, τArg] using
      (Real.continuousAt_log (div_ne_zero hy.ne' hτ.ne') : ContinuousAt Real.log (y / τ))
  have hlogCont : ContinuousAt (Real.log ∘ divArg) ((x, y), τ) := by
    simpa [Function.comp] using hlogAt.comp hdivCont
  have hslackCont : ContinuousAt slackArg ((x, y), τ) := by
    exact (hτCont.mul hlogCont).sub hx
  have hslackLogAt : ContinuousAt Real.log (slackArg ((x, y), τ)) := by
    simpa [slackArg, xArg, yArg, τArg, divArg] using
      (Real.continuousAt_log (ne_of_gt harg) :
        ContinuousAt Real.log (τ * Real.log (y / τ) - x))
  have hyLogAt : ContinuousAt Real.log (yArg ((x, y), τ)) := by
    simpa [yArg] using (Real.continuousAt_log hy.ne' : ContinuousAt Real.log y)
  have hτLogAt : ContinuousAt Real.log (τArg ((x, y), τ)) := by
    simpa [τArg] using (Real.continuousAt_log hτ.ne' : ContinuousAt Real.log τ)
  have hyLogCont : ContinuousAt (Real.log ∘ yArg) ((x, y), τ) := by
    simpa [Function.comp] using hyLogAt.comp hyCont
  have hτLogCont : ContinuousAt (Real.log ∘ τArg) ((x, y), τ) := by
    simpa [Function.comp] using hτLogAt.comp hτCont
  have hmodel : ContinuousAt barrierExpr ((x, y), τ) := by
    -- Each logarithm is continuous because its argument is strictly positive on the interior.
    exact ((hslackLogAt.comp hslackCont).neg.sub hyLogCont).sub hτLogCont
  have hformula :
      barrier =
        barrierExpr := by
    funext p
    rcases p with ⟨⟨x', y'⟩, τ'⟩
    simp [barrierExpr, slackArg, xArg, yArg, τArg, divArg, barrier_apply]
  simpa [hformula] using hmodel.continuousWithinAt

/-- Every closure point of the scalar exponential cone has
nonnegative `τ`. -/
private lemma scale_nonneg_of_mem_closure
    {z : ((ℝ × ℝ) × ℝ)} (hz : z ∈ closure domain) :
    0 ≤ z.2 := by
  -- The scalar cone is contained in the closed half-space `τ ≥ 0`, and closedness passes to the
  -- closure.
  have hsubset : closure domain ⊆ Prod.snd ⁻¹' Set.Ici (0 : ℝ) := by
    refine closure_minimal ?_ ?_
    · intro p hp
      exact le_of_lt ((mem_domain_iff p.1.1 p.1.2 p.2).1 hp).2
    · simpa using (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).preimage continuous_snd
  exact hsubset hz

/-- Along a sequence in the strict scalar region converging to a
frontier point of `closure domain`, the scalar exponential-cone barrier tends to
`+∞`. -/
theorem tendsto_barrier_atTop_of_tendsto_frontier
    (z : ℕ → interior (closure domain)) {zBar : ((ℝ × ℝ) × ℝ)}
    (hz : Tendsto (fun k ↦ (z k : ((ℝ × ℝ) × ℝ))) atTop (nhds zBar))
    (hzBar : zBar ∈ frontier (closure domain)) :
    Tendsto (fun k ↦ barrier (z k)) atTop atTop := by
  let xSeq : ℕ → ℝ := fun k ↦ (z k).1.1.1
  let ySeq : ℕ → ℝ := fun k ↦ (z k).1.1.2
  let τSeq : ℕ → ℝ := fun k ↦ (z k).1.2
  let slackSeq : ℕ → ℝ := fun k ↦ logSlack (z k)
  have hxSeq : Tendsto xSeq atTop (nhds zBar.1.1) := by
    exact (continuous_fst.fst.tendsto zBar).comp hz
  have hySeq : Tendsto ySeq atTop (nhds zBar.1.2) := by
    exact (continuous_fst.snd.tendsto zBar).comp hz
  have hτSeq : Tendsto τSeq atTop (nhds zBar.2) := by
    exact (continuous_snd.tendsto zBar).comp hz
  have hstrict (k : ℕ) :
      0 < τSeq k ∧ τSeq k * Real.exp (xSeq k / τSeq k) < ySeq k := by
    simpa [xSeq, ySeq, τSeq] using
      (mem_interior_closure_iff (z k).1.1.1 (z k).1.1.2 (z k).1.2).1
        (z k).2
  have hτ_pos : ∀ k : ℕ, 0 < τSeq k := fun k ↦ (hstrict k).1
  have hy_pos : ∀ k : ℕ, 0 < ySeq k := by
    intro k
    exact lt_trans (mul_pos (hτ_pos k) (Real.exp_pos _)) (hstrict k).2
  have hslack_pos : ∀ k : ℕ, 0 < slackSeq k := by
    intro k
    have hdiv : Real.exp (xSeq k / τSeq k) < ySeq k / τSeq k := by
      exact (lt_div_iff₀ (hτ_pos k)).2 <| by simpa [mul_comm] using (hstrict k).2
    have hratio : xSeq k / τSeq k < Real.log (ySeq k / τSeq k) := by
      exact (Real.lt_log_iff_exp_lt (div_pos (hy_pos k) (hτ_pos k))).2 hdiv
    have hlt : xSeq k < τSeq k * Real.log (ySeq k / τSeq k) := by
      simpa [mul_comm] using (div_lt_iff₀ (hτ_pos k)).1 hratio
    dsimp [slackSeq, logSlack]
    linarith
  have hzBar_mem : zBar ∈ closure domain := by
    simpa [frontier, closure_closure] using hzBar.1
  have hzBar_not_int : zBar ∉ interior (closure domain) := by
    simpa [frontier, closure_closure] using hzBar.2
  have hτ_nonneg : 0 ≤ zBar.2 :=
    scale_nonneg_of_mem_closure hzBar_mem
  rcases eq_or_lt_of_le hτ_nonneg with hτ_zero | hτ_pos_bar
  · -- If `τ → 0+`, the `-log τ` summand drives the barrier to `+∞`.
    have hτ0 : Tendsto τSeq atTop (nhds 0) := by
      simpa [τSeq, hτ_zero] using hτSeq
    have hτWithin : Tendsto τSeq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [nhdsWithin]
      refine Filter.tendsto_inf.2 ?_
      refine ⟨hτ0, ?_⟩
      exact Filter.tendsto_principal.2 <|
        Filter.Eventually.of_forall hτ_pos
    have hlogτ : Tendsto (fun k ↦ Real.log (τSeq k)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hτWithin
    have hactive : Tendsto (fun k ↦ -Real.log (τSeq k)) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro b
      filter_upwards [Filter.tendsto_atBot.1 hlogτ (-b)] with k hk
      linarith
    let By : ℝ := |zBar.1.2| + 1
    let Bx : ℝ := |zBar.1.1| + 1
    let Bs : ℝ := By + Bx
    have hBy_pos : 0 < By := by
      dsimp [By]
      positivity
    have hBs_pos : 0 < Bs := by
      dsimp [Bs]
      positivity
    have hy_upper : ∀ᶠ k in atTop, ySeq k < By := by
      have hmem : Set.Iio By ∈ nhds zBar.1.2 := by
        have hlt : zBar.1.2 < By := by
          dsimp [By]
          have hle : zBar.1.2 ≤ |zBar.1.2| := le_abs_self zBar.1.2
          linarith
        exact Iio_mem_nhds hlt
      exact hySeq hmem
    have hx_lower : ∀ᶠ k in atTop, -Bx < xSeq k := by
      have hmem : Set.Ioi (-Bx) ∈ nhds zBar.1.1 := by
        have hlt : -Bx < zBar.1.1 := by
          dsimp [Bx]
          have hle : -|zBar.1.1| ≤ zBar.1.1 := neg_abs_le zBar.1.1
          linarith
        exact Ioi_mem_nhds hlt
      exact hxSeq hmem
    have hdom :
        ∀ᶠ k in atTop,
          (-Real.log Bs - Real.log By) + (-Real.log (τSeq k)) ≤
            barrier (z k) := by
      filter_upwards [hy_upper, hx_lower] with k hyk hxk
      have hslack_upper : slackSeq k < Bs := by
        have haux :
            τSeq k * Real.log (ySeq k / τSeq k) - xSeq k ≤ ySeq k - xSeq k := by
          have hlog_le :
              Real.log (ySeq k / τSeq k) ≤ ySeq k / τSeq k - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (hy_pos k) (hτ_pos k))
          have hmul :
              τSeq k * Real.log (ySeq k / τSeq k) ≤ ySeq k - τSeq k := by
            have := mul_le_mul_of_nonneg_left hlog_le (hτ_pos k).le
            have hrewrite : τSeq k * (ySeq k / τSeq k - 1) = ySeq k - τSeq k := by
              field_simp [(hτ_pos k).ne']
            simpa [hrewrite] using this
          have hlog_bound : τSeq k * Real.log (ySeq k / τSeq k) ≤ ySeq k := by
            calc
              τSeq k * Real.log (ySeq k / τSeq k) ≤ ySeq k - τSeq k := hmul
              _ ≤ ySeq k := by linarith [hτ_pos k]
          exact sub_le_sub_right hlog_bound (xSeq k)
        have hyx : ySeq k - xSeq k < Bs := by
          dsimp [Bs]
          linarith
        dsimp [slackSeq, logSlack]
        exact lt_of_le_of_lt haux hyx
      have hterm :
          (-Real.log Bs - Real.log By) + (-Real.log (τSeq k)) ≤
            -Real.log (slackSeq k) - Real.log (ySeq k) - Real.log (τSeq k) := by
        have hslog : -Real.log Bs ≤ -Real.log (slackSeq k) := by
          have hs : Real.log (slackSeq k) ≤ Real.log Bs :=
            Real.log_le_log (hslack_pos k) hslack_upper.le
          linarith
        have hylog : -Real.log By ≤ -Real.log (ySeq k) := by
          have hy' : Real.log (ySeq k) ≤ Real.log By :=
            Real.log_le_log (hy_pos k) hyk.le
          linarith
        linarith
      rw [barrier_apply]
      dsimp [xSeq, ySeq, τSeq, slackSeq, logSlack] at hterm ⊢
      linarith
    have hshift : Tendsto
        (fun k ↦ (-Real.log Bs - Real.log By) + (-Real.log (τSeq k))) atTop atTop := by
      have hadd : Tendsto (fun t : ℝ ↦ (-Real.log Bs - Real.log By) + t) atTop atTop := by
        rw [Filter.Tendsto]
        simpa [Filter.map_map, add_comm, add_left_comm, add_assoc] using
          le_of_eq (Filter.map_add_atTop_eq (-Real.log Bs - Real.log By))
      exact hadd.comp hactive
    exact tendsto_atTop_mono' atTop hdom hshift
  · -- If `τ̄ > 0`, the frontier condition forces the slack to vanish.
    have hyBar : 0 < zBar.1.2 := by
      have hslack_nonneg : 0 ≤ slack zBar :=
        slack_nonneg_of_mem_closure hzBar_mem hτ_pos_bar
      have hpos : 0 < zBar.2 * Real.exp (zBar.1.1 / zBar.2) := by
        exact mul_pos hτ_pos_bar (Real.exp_pos _)
      dsimp [slack] at hslack_nonneg
      linarith
    have hslack_nonneg : 0 ≤ logSlack zBar :=
      logSlack_nonneg_of_mem_closure hzBar_mem hτ_pos_bar
    have hslack_zero : logSlack zBar = 0 := by
      have hnot_pos : ¬ 0 < logSlack zBar := by
        intro hpos
        have hmem :
            zBar ∈ interior (closure domain) := by
          rcases zBar with ⟨⟨xBar, yBar⟩, τBar⟩
          have hratio : xBar / τBar < Real.log (yBar / τBar) := by
            have hlt : xBar < τBar * Real.log (yBar / τBar) := by
              dsimp [logSlack] at hpos
              linarith
            have hlt' : xBar < Real.log (yBar / τBar) * τBar := by
              simpa [mul_comm] using hlt
            exact (div_lt_iff₀ hτ_pos_bar).2 hlt'
          have hdiv : Real.exp (xBar / τBar) < yBar / τBar := by
            exact (Real.lt_log_iff_exp_lt (div_pos hyBar hτ_pos_bar)).1 hratio
          have hstrict' : τBar * Real.exp (xBar / τBar) < yBar := by
            simpa [mul_comm] using (lt_div_iff₀ hτ_pos_bar).1 hdiv
          exact
            (mem_interior_closure_iff xBar yBar τBar).2
              ⟨hτ_pos_bar, hstrict'⟩
        exact hzBar_not_int hmem
      exact le_antisymm (le_of_not_gt hnot_pos) hslack_nonneg
    have hslackTendsto : Tendsto slackSeq atTop (nhds 0) := by
      have hcont : ContinuousAt logSlack zBar :=
        continuousAt_logSlack hτ_pos_bar hyBar
      rw [← hslack_zero]
      exact hcont.tendsto.comp hz
    have hslackWithin : Tendsto slackSeq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [nhdsWithin]
      refine Filter.tendsto_inf.2 ?_
      refine ⟨hslackTendsto, ?_⟩
      exact Filter.tendsto_principal.2 <|
        Filter.Eventually.of_forall hslack_pos
    have hlogslack : Tendsto (fun k ↦ Real.log (slackSeq k)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hslackWithin
    have hactive : Tendsto (fun k ↦ -Real.log (slackSeq k)) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro b
      filter_upwards [Filter.tendsto_atBot.1 hlogslack (-b)] with k hk
      linarith
    let By : ℝ := |zBar.1.2| + 1
    let Bτ : ℝ := zBar.2 + 1
    have hBy_pos : 0 < By := by
      dsimp [By]
      positivity
    have hBτ_pos : 0 < Bτ := by
      dsimp [Bτ]
      positivity
    have hy_upper : ∀ᶠ k in atTop, ySeq k < By := by
      have hmem : Set.Iio By ∈ nhds zBar.1.2 := by
        have hlt : zBar.1.2 < By := by
          dsimp [By]
          have hle : zBar.1.2 ≤ |zBar.1.2| := le_abs_self zBar.1.2
          linarith
        exact Iio_mem_nhds hlt
      exact hySeq hmem
    have hτ_upper : ∀ᶠ k in atTop, τSeq k < Bτ := by
      have hmem : Set.Iio Bτ ∈ nhds zBar.2 := by
        have hlt : zBar.2 < Bτ := by
          dsimp [Bτ]
          linarith
        exact Iio_mem_nhds hlt
      exact hτSeq hmem
    have hdom :
        ∀ᶠ k in atTop,
          (-Real.log By - Real.log Bτ) + (-Real.log (slackSeq k)) ≤
            barrier (z k) := by
      filter_upwards [hy_upper, hτ_upper] with k hyk hτk
      have hylog : -Real.log By ≤ -Real.log (ySeq k) := by
        have hy' : Real.log (ySeq k) ≤ Real.log By :=
          Real.log_le_log (hy_pos k) hyk.le
        linarith
      have hτlog : -Real.log Bτ ≤ -Real.log (τSeq k) := by
        have hτ' : Real.log (τSeq k) ≤ Real.log Bτ :=
          Real.log_le_log (hτ_pos k) hτk.le
        linarith
      have hterm :
          (-Real.log By - Real.log Bτ) + (-Real.log (slackSeq k)) ≤
            -Real.log (slackSeq k) - Real.log (ySeq k) - Real.log (τSeq k) := by
        linarith
      cases h : (z k).1 with
      | mk xy τ =>
        obtain ⟨x, y⟩ := xy
        simpa [xSeq, ySeq, τSeq, slackSeq, h, barrier_apply, logSlack] using hterm
    have hshift : Tendsto
        (fun k ↦ (-Real.log By - Real.log Bτ) + (-Real.log (slackSeq k))) atTop atTop := by
      have hadd : Tendsto (fun t : ℝ ↦ (-Real.log By - Real.log Bτ) + t) atTop atTop := by
        rw [Filter.Tendsto]
        simpa [Filter.map_map, add_comm, add_left_comm, add_assoc] using
          le_of_eq (Filter.map_add_atTop_eq (-Real.log By - Real.log Bτ))
      exact hadd.comp hactive
    exact tendsto_atTop_mono' atTop hdom hshift

end ExponentialCone
