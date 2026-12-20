/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Optimization.Proximal.WithTop
public import ReasLib.Topology.Semicontinuity.WithTop
import Mathlib.Topology.Maps.Proper.Basic
import ReasLib.Topology.Semicontinuity.CompactMinimizers

/-!
# Regularity of proximal sets and Moreau envelopes

For a proper lower-semicontinuous function bounded below on a proper normed
group, a positive quadratic coefficient gives compact finite sublevels and
a nonempty compact proximal set. In Euclidean space the Moreau envelope is
finite and jointly continuous in the center and positive time. The module
also proves convergence of the original function values along convergent
proximal minimizers when the centers and nonnegative penalty coefficients
are uniformly bounded.
-/

public section

open Filter
open scoped Topology

namespace Moreau

/-- A finite sublevel of the quadratic objective lies in a
ball controlled by a real lower bound and a positive floor on the penalty coefficient. -/
private lemma objectiveSublevelSubsetClosedBall {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {b a₀ a : ℝ} (hb : ∀ u, (b : WithTop ℝ) ≤ σ u)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (x : E) (r : ℝ) :
    {u | objective σ a x u ≤ (r : WithTop ℝ)} ⊆
      Metric.closedBall x (max 1 ((r - b) / a₀)) := by
  intro u hu
  -- The lower bound on `σ` turns objective control into a real quadratic bound.
  have hsum : (b : WithTop ℝ) + ↑(a * ‖u - x‖ ^ 2) ≤ (r : WithTop ℝ) := calc
    (b : WithTop ℝ) + ↑(a * ‖u - x‖ ^ 2) ≤ σ u + ↑(a * ‖u - x‖ ^ 2) :=
      add_le_add_left (hb u) _
    _ ≤ (r : WithTop ℝ) := (objective_apply σ a x u) ▸ hu
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at hsum
  have hquad : a₀ * ‖u - x‖ ^ 2 ≤ r - b :=
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (le_sub_iff_add_le'.mpr hsum)
  -- Outside the ball the norm exceeds `1`, so its square exceeds the linear bound.
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! hout
  have hone := (le_max_left 1 ((r - b) / a₀)).trans_lt hout
  have hratio := (le_max_right 1 ((r - b) / a₀)).trans_lt hout
  have hlin : r - b < a₀ * ‖u - x‖ := by
    rw [mul_comm a₀]
    exact (div_lt_iff₀ ha₀).mp hratio
  have hsq : ‖u - x‖ ≤ ‖u - x‖ ^ 2 := by
    simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right hone.le (norm_nonneg (u - x))
  exact hlin.not_ge ((mul_le_mul_of_nonneg_left hsq ha₀.le).trans hquad)

/-- For a lower-semicontinuous input, the quadratic objective is jointly lower semicontinuous
in the candidate point and parameters with continuously varying center and coefficient. -/
theorem lowerSemicontinuous_objective_prod {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] {σ : E → WithTop ℝ} {a : P → ℝ} {x : P → E}
    (hσ : LowerSemicontinuous σ) (ha : Continuous a) (hx : Continuous x) :
    LowerSemicontinuous (fun q : P × E ↦ objective σ (a q.1) (x q.1) q.2) := by
  -- The only moving term besides `σ` is a continuous real penalty.
  simp only [objective_apply]
  exact (hσ.comp continuous_snd).withTop_add_continuous_real
    ((ha.comp continuous_fst).mul ((continuous_snd.sub (hx.comp continuous_fst)).norm.pow 2))

/-- With a fixed center and coefficient, the quadratic
objective is lower semicontinuous in the candidate point. -/
private lemma lowerSemicontinuousObjectiveAtCenter {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} (hσ : LowerSemicontinuous σ) (a : ℝ) (x : E) :
    LowerSemicontinuous (objective σ a x) := by
  -- Specialize joint lower semicontinuity along the constant parameter section.
  exact (lowerSemicontinuous_objective_prod hσ
    (continuous_const : Continuous (fun _ : Unit ↦ a))
    (continuous_const : Continuous (fun _ : Unit ↦ x))).comp
      ((continuous_const : Continuous (fun _ : E ↦ ())).prodMk continuous_id)

/-- On a proper space, a lower-semicontinuous quadratic objective with positive coefficient
and a real lower bound on its input function has compact finite sublevels. -/
theorem isCompact_objective_sublevel {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {σ : E → WithTop ℝ} {b a : ℝ} (hb : ∀ u, (b : WithTop ℝ) ≤ σ u)
    (ha : 0 < a) {x : E} (hLsc : LowerSemicontinuous (objective σ a x)) (r : ℝ) :
    IsCompact {u | objective σ a x u ≤ (r : WithTop ℝ)} := by
  -- The closed sublevel sits in a compact closed ball.
  exact (isCompact_closedBall x _).of_isClosed_subset (hLsc.isClosed_preimage (r : WithTop ℝ))
    (objectiveSublevelSubsetClosedBall hb ha le_rfl x r)

/-- A proximal point at the reciprocal of `t` minimizes
the objective with the envelope coefficient. -/
private lemma minAtReciprocal {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {t : ℝ} {u x : E} (hu : u ∈ prox σ t⁻¹ x) :
    ∀ v, objective σ (1 / (2 * t)) x u ≤ objective σ (1 / (2 * t)) x v := by
  -- Express membership as a pointwise comparison at the matching coefficient.
  have hCoeff : t⁻¹ / 2 = 1 / (2 * t) := by rw [inv_div_left, one_div]
  simpa only [hCoeff, isMinOn_univ_iff] using mem_prox_iff.mp hu

/-- At a point with real `σ`-value the objective is the
coercion of the corresponding real sum. -/
private lemma objective_of_eq_coe {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {u x : E} {a s : ℝ} (hu : σ u = (s : WithTop ℝ)) :
    objective σ a x u = (↑(s + a * ‖u - x‖ ^ 2) : WithTop ℝ) := by
  -- The finite penalty adds inside the real coercion.
  rw [objective_apply, hu, WithTop.coe_add]

/-- A global minimum of a quadratic objective with
proper `σ` is finite. -/
private lemma objective_ne_top_of_isMin {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {u x : E} {a : ℝ} (hProper : WithTop.IsProper σ)
    (hu : ∀ v, objective σ a x u ≤ objective σ a x v) : objective σ a x u ≠ ⊤ := by
  -- Compare with the finite value at a point supplied by properness.
  obtain ⟨w, s, hw⟩ := (WithTop.isProper_iff σ).mp hProper
  have hwlt : objective σ a x w < ⊤ := by
    rw [objective_of_eq_coe hw]
    exact WithTop.coe_lt_top _
  exact (lt_of_le_of_lt (hu w) hwlt).ne

/-- A proximal minimizer of a proper function lies in its effective domain. -/
theorem value_lt_top_of_mem_prox {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {a : ℝ} {x u : E}
    (hProper : WithTop.IsProper σ) (hu : u ∈ prox σ a x) : σ u < ⊤ := by
  have hFinite := lt_top_iff_ne_top.mpr
    (objective_ne_top_of_isMin hProper (isMinOn_univ_iff.mp (mem_prox_iff.mp hu)))
  rw [objective_apply] at hFinite
  exact (WithTop.add_lt_top.mp hFinite).1

/-- In a proper normed additive commutative group, a proper, lower-semicontinuous
objective with bounded-below range has a nonempty compact proximal set at every center
and every positive proximal parameter. -/
theorem nonempty_isCompact_prox_of_pos {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (σ : E → WithTop ℝ) (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) (x : E) (c : ℝ) (hc : 0 < c) :
    (prox σ c x).Nonempty ∧ IsCompact (prox σ c x) := by
  obtain ⟨b, hb⟩ := hProper.exists_real_lower_bound hBounded
  obtain ⟨w, s, hw⟩ := (WithTop.isProper_iff σ).mp hProper
  let r := s + (c / 2) * ‖w - x‖ ^ 2
  have hfinite : objective σ (c / 2) x w = (r : WithTop ℝ) := objective_of_eq_coe hw
  have hLscObj := lowerSemicontinuousObjectiveAtCenter hLsc (c / 2) x
  have hCompact := isCompact_objective_sublevel hb (half_pos hc) hLscObj r
  have hNonempty : (objective σ (c / 2) x ⁻¹' Set.Iic (r : WithTop ℝ)).Nonempty :=
    ⟨w, hfinite.le⟩
  have hmin := hLscObj.nonempty_isCompact_isMinOn_of_isCompact_sublevel hNonempty hCompact
  have hset : prox σ c x = {u | IsMinOn (objective σ (c / 2) x) Set.univ u} := by
    ext u
    exact mem_prox_iff
  rw [hset]
  exact hmin

/-- For a proper, lower-semicontinuous Euclidean objective bounded below,
the proximal set at the reciprocal of a positive time is nonempty. -/
theorem prox_nonempty {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : 0 < t) :
    (Moreau.prox σ t⁻¹ x).Nonempty := by
  exact (nonempty_isCompact_prox_of_pos σ hProper hLsc hBounded x t⁻¹ (inv_pos.mpr ht)).1

/-- For a proper, lower-semicontinuous Euclidean objective bounded below,
the full proximal set at the reciprocal of a positive time is compact. -/
theorem isCompact_prox {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : 0 < t) :
    IsCompact (Moreau.prox σ t⁻¹ x) := by
  exact (nonempty_isCompact_prox_of_pos σ hProper hLsc hBounded x t⁻¹ (inv_pos.mpr ht)).2

/-- For a proper, lower-semicontinuous Euclidean objective bounded below,
the Moreau envelope is finite at every center and positive time. -/
theorem envelope_finite {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : 0 < t) :
    Moreau.envelope σ t x ∈ Set.Ioo (⊥ : EReal) ⊤ := by
  -- The envelope is the lifted value at a minimizer, and that value is finite.
  obtain ⟨u, hu⟩ := prox_nonempty σ hProper hLsc hBounded x t ht
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    (objective_ne_top_of_isMin hProper (minAtReciprocal hu))
  have heq : envelope σ t x = (r : EReal) := by
    rw [envelope_eq_of_mem_prox ht hu, ← hr]
    rfl
  rw [heq]
  exact ⟨EReal.bot_lt_coe r, EReal.coe_lt_top r⟩

/-- Near a parameter with positive quadratic coefficient,
every candidate in a fixed finite sublevel belongs to one common closed ball. -/
private lemma eventuallyObjectiveSublevelSubsetClosedBall {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] {σ : E → WithTop ℝ} {b : ℝ} (hb : ∀ u, (b : WithTop ℝ) ≤ σ u)
    {a : P → ℝ} {x : P → E} {p₀ : P} (ha : ContinuousAt a p₀) (hx : ContinuousAt x p₀)
    (hpos : 0 < a p₀) (r : ℝ) : ∃ R : ℝ, ∀ᶠ p in 𝓝 p₀,
      {u | objective σ (a p) (x p) u ≤ (r : WithTop ℝ)} ⊆ Metric.closedBall (x p₀) R := by
  -- Use half the reference coefficient as a local floor, and bound the center's motion.
  let a₀ := a p₀ / 2
  let radius := max 1 ((r - b) / a₀)
  have ha₀ : 0 < a₀ := half_pos hpos
  have haNear : ∀ᶠ p in 𝓝 p₀, a₀ < a p :=
    continuousAt_const.eventually_lt ha (half_lt_self hpos)
  have hclose : dist (x p₀) (x p₀) < 1 := by
    rw [dist_self]
    exact zero_lt_one
  have hxNear : ∀ᶠ p in 𝓝 p₀, dist (x p) (x p₀) < 1 :=
    (hx.dist continuousAt_const).eventually_lt continuousAt_const hclose
  refine ⟨radius + 1, ?_⟩
  filter_upwards [haNear, hxNear] with p hap hxp
  intro u hu
  have huBall : u ∈ Metric.closedBall (x p) radius :=
    objectiveSublevelSubsetClosedBall hb ha₀ hap.le (x p) r hu
  -- Recenter the sublevel ball at the reference point by the triangle inequality.
  exact Metric.mem_closedBall.mpr <| (dist_triangle u (x p) (x p₀)).trans
    (add_le_add (Metric.mem_closedBall.mp huBall) hxp.le)

/-- The projection of a closed sublevel restricted to a
compact set of candidates is closed in the parameter space. -/
private lemma isClosed_compactSublevelProjection {P E V : Type*} [TopologicalSpace P]
    [TopologicalSpace E] [LinearOrder V] {F : P × E → V} (hF : LowerSemicontinuous F)
    {K : Set E} (hK : IsCompact K) (c : V) :
    IsClosed {p | ∃ u ∈ K, F (p, u) ≤ c} := by
  -- Restrict the sublevel to the compact factor and project along it.
  let sublevel : Set (P × K) := {q | F (q.1, q.2) ≤ c}
  have hinc : Continuous (fun q : P × K ↦ (q.1, (q.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hs : IsClosed sublevel := (hF.comp hinc).isClosed_preimage c
  have hclosed : IsClosed ((Prod.fst : P × K → P) '' sublevel) :=
    @isClosedMap_fst_of_compactSpace P K _ _ (isCompact_iff_compactSpace.mp hK) sublevel hs
  have hproj : (Prod.fst : P × K → P) '' sublevel = {p | ∃ u ∈ K, F (p, u) ≤ c} := by
    ext p
    constructor
    · rintro ⟨⟨q, u⟩, hq, rfl⟩
      exact ⟨u, u.property, hq⟩
    · rintro ⟨u, hu, hle⟩
      exact ⟨(p, ⟨u, hu⟩), hle, rfl⟩
  rwa [hproj] at hclosed

/-- At a fixed candidate with real `σ`-value, the
lifted objective is continuous in the varying penalty coefficient and center. -/
private lemma continuousLiftedObjective {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {a : P → ℝ} {x : P → E} {u : E} {s : ℝ}
    (ha : Continuous a) (hx : Continuous x) (hu : σ u = (s : WithTop ℝ)) :
    Continuous (fun p ↦ (WithBot.some (objective σ (a p) (x p) u) : EReal)) := by
  -- At this candidate the objective is the embedding of a continuous real-valued sum.
  have hsum : Continuous (fun p ↦ s + a p * ‖u - x p‖ ^ 2) :=
    continuous_const.add (ha.mul ((continuous_const.sub hx).norm.pow 2))
  refine (continuous_coe_real_ereal.comp hsum).congr fun p ↦ ?_
  exact (congrArg WithBot.some (objective_of_eq_coe hu)).symm

/-- For a proper, lower-semicontinuous Euclidean objective bounded below,
the Moreau envelope is jointly continuous in the center and positive time. -/
theorem continuousOn_envelope {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Moreau.envelope σ p.2 p.1)
      {p | 0 < p.2} := by
  -- Restrict to positive times so the center and quadratic coefficient are continuous.
  let E := EuclideanSpace ℝ (Fin d)
  let P := {p : E × ℝ // 0 < p.2}
  let center : P → E := fun p ↦ p.val.1
  let time : P → ℝ := fun p ↦ p.val.2
  let a : P → ℝ := fun p ↦ 1 / (2 * time p)
  let value : P → EReal := fun p ↦ envelope σ (time p) (center p)
  have htime (p : P) : 0 < time p := p.property
  have hdenom (p : P) : 0 < 2 * time p := mul_pos two_pos (htime p)
  have hcenter : Continuous center := continuous_fst.comp continuous_subtype_val
  have htimeCont : Continuous time := continuous_snd.comp continuous_subtype_val
  have ha : Continuous a :=
    continuous_const.div (continuous_const.mul htimeCont) fun p ↦ (hdenom p).ne'
  have hle (p : P) (u : E) : value p ≤ WithBot.some (objective σ (a p) (center p) u) := by
    exact le_trans (le_of_eq (envelope_eq_iInf σ (time p) (center p))) (iInf_le _ u)
  have hattains (p : P) : ∃ u : E, value p = WithBot.some (objective σ (a p) (center p) u) := by
    obtain ⟨u, hu⟩ := prox_nonempty σ hProper hLsc hBounded (center p) (time p) (htime p)
    exact ⟨u, envelope_eq_of_mem_prox (htime p) hu⟩
  obtain ⟨b, hb⟩ := hProper.exists_real_lower_bound hBounded
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_lower_upperSemicontinuous.mpr ?_ : Continuous value)
  constructor
  · -- A compact sublevel projection misses the reference point at every lower threshold.
    intro p₀ c
    cases c using EReal.rec with
    | bot =>
      intro _
      exact Eventually.of_forall fun p ↦ (envelope_finite σ hProper hLsc hBounded
        (center p) (time p) (htime p)).1
    | coe r =>
      intro hr
      obtain ⟨R, hR⟩ := eventuallyObjectiveSublevelSubsetClosedBall hb
        ha.continuousAt hcenter.continuousAt (one_div_pos.mpr (hdenom p₀)) r
      let K := Metric.closedBall (center p₀) R
      let S : Set P := {p | ∃ u ∈ K, objective σ (a p) (center p) u ≤ (r : WithTop ℝ)}
      have hclosed : IsClosed S := isClosed_compactSublevelProjection
        (lowerSemicontinuous_objective_prod hLsc ha hcenter) (isCompact_closedBall _ _) (r : WithTop ℝ)
      have hout : p₀ ∉ S := by
        rintro ⟨u, _, hu⟩
        exact hr.not_ge ((hle p₀ u).trans (WithBot.coe_le_coe.mpr hu))
      -- Nearby minimizers at or below the threshold would lie in that same projection.
      filter_upwards [hR, hclosed.isOpen_compl.eventually_mem hout] with p hpBound hpOutside
      refine lt_of_not_ge fun hp ↦ hpOutside ?_
      obtain ⟨u, hu⟩ := hattains p
      have hsub : objective σ (a p) (center p) u ≤ (r : WithTop ℝ) :=
        WithBot.coe_le_coe.mp (hu ▸ hp)
      exact ⟨u, hpBound hsub, hsub⟩
    | top =>
      intro hc
      exact (not_lt_of_ge le_top hc).elim
  · -- Freeze one minimizer at the reference point to obtain a continuous upper bound.
    intro p₀ c hc
    obtain ⟨u, hu⟩ := prox_nonempty σ hProper hLsc hBounded (center p₀) (time p₀) (htime p₀)
    have hObj := objective_ne_top_of_isMin hProper (minAtReciprocal hu)
    have hFinite : σ u ≠ ⊤ := by
      intro htop
      apply hObj
      rw [objective_apply, htop, WithTop.top_add]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hFinite
    have hcont := continuousLiftedObjective ha hcenter hs.symm
    have htouch : value p₀ = WithBot.some (objective σ (a p₀) (center p₀) u) :=
      envelope_eq_of_mem_prox (htime p₀) hu
    exact (hcont.continuousAt.eventually_lt continuousAt_const (htouch ▸ hc)).mono
      fun p hp ↦ (hle p u).trans_lt hp

open Set in
/-- Comparing a proximal minimizer with `w` bounds its value by
`σ w` plus the difference of the two penalties. -/
private lemma value_le_add_penalty_difference {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {t : ℝ} {p u : E} (hu : u ∈ Moreau.prox σ t p) (w : E) :
    σ u ≤ σ w + (↑((t / 2) * ‖w - p‖ ^ 2 - (t / 2) * ‖u - p‖ ^ 2 : ℝ) : WithTop ℝ) := by
  -- Cancel the finite penalty of the minimizing point from the comparison.
  have hMin := (isMinOn_univ_iff.mp (Moreau.mem_prox_iff.mp hu)) w
  simp only [Moreau.objective_apply] at hMin
  have hFinite : (↑((t / 2) * ‖u - p‖ ^ 2 : ℝ) : WithTop ℝ) ≠ ⊤ := WithTop.coe_ne_top
  refine (WithTop.add_le_add_iff_right hFinite).mp ?_
  rw [add_assoc, ← WithTop.coe_add, sub_add_cancel]
  exact hMin

open Set in
/-- Along converging proximal minimizers with bounded centers and
bounded nonnegative coefficients, a lower semicontinuous objective converges in value. -/
theorem tendsto_value_of_mem_prox_of_bounded_centers {E : Type*} [NormedAddCommGroup E]
    {σ : E → WithTop ℝ} {u p : ℕ → E} {t : ℕ → ℝ} {w : E} {T P : ℝ}
    (hσ : LowerSemicontinuousAt σ w) (hLim : Tendsto u atTop (𝓝 w))
    (hProx : ∀ k, u k ∈ Moreau.prox σ (t k) (p k))
    (ht : ∀ k, 0 ≤ t k ∧ t k ≤ T) (hp : ∀ k, ‖p k‖ ≤ P) :
    Tendsto (σ ∘ u) atTop (𝓝 (σ w)) := by
  -- Uniform bounds on the norm sum leave a single factor tending to zero.
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto u hLim).exists_norm_le
  let C : ℝ := T / 2 * (‖w‖ + P + (R + P))
  have hSum k : ‖w - p k‖ + ‖u k - p k‖ ≤ ‖w‖ + P + (R + P) :=
    add_le_add ((norm_sub_le _ _).trans (add_le_add_right (hp k) _))
      ((norm_sub_le _ _).trans (add_le_add (hR _ (mem_range_self k)) (hp k)))
  have hBound k : (t k / 2) * ‖w - p k‖ ^ 2 - (t k / 2) * ‖u k - p k‖ ^ 2 ≤
      C * dist (u k) w := by
    have hDiff : ‖w - p k‖ - ‖u k - p k‖ ≤ dist (u k) w := by
      rw [dist_comm, dist_eq_norm]
      simpa only [sub_sub_sub_cancel_right] using norm_sub_norm_le (w - p k) (u k - p k)
    have htNonneg := div_nonneg (ht k).1 zero_le_two
    calc
      _ = (t k / 2 * (‖w - p k‖ + ‖u k - p k‖)) * (‖w - p k‖ - ‖u k - p k‖) := by ring
      _ ≤ (t k / 2 * (‖w - p k‖ + ‖u k - p k‖)) * dist (u k) w :=
        mul_le_mul_of_nonneg_left hDiff
          (mul_nonneg htNonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ C * dist (u k) w := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        exact mul_le_mul (div_le_div_of_nonneg_right (ht k).2 zero_le_two) (hSum k)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (div_nonneg ((ht k).1.trans (ht k).2) zero_le_two)
  have hUpper k : σ (u k) ≤ σ w + (↑(C * dist (u k) w) : WithTop ℝ) :=
    (value_le_add_penalty_difference (hProx k) w).trans
      (add_le_add_right (WithTop.coe_le_coe.mpr (hBound k)) _)
  -- Lower semicontinuity supplies the lower order neighborhoods. For a strict upper
  -- neighborhood the limit is finite, so use continuity of the real-valued bound.
  refine tendsto_order.mpr ⟨fun r hr ↦ hLim.eventually (hσ r hr), fun r hr ↦ ?_⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hr)
  have hDist := tendsto_iff_dist_tendsto_zero.mp hLim
  have hReal : Tendsto (fun k ↦ a + C * dist (u k) w) atTop (𝓝 a) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := C)).mul hDist)
  have hCoerced : Tendsto (fun k ↦ (↑(a + C * dist (u k) w) : WithTop ℝ)) atTop (𝓝 (σ w)) := by
    rw [← ha]
    exact (WithTop.continuous_coe.tendsto a).comp hReal
  refine (hCoerced.eventually_lt_const hr).mono fun k hk ↦ (hUpper k).trans_lt ?_
  rwa [← ha, ← WithTop.coe_add]

open Set in
/-- A converging sequence shifted by bounded inverse-scaled gradients
has bounded proximal centers. -/
theorem exists_norm_le_inv_smul_sub_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℕ → E} {x y : E} {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ k, a ≤ t k) (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    ∃ P : ℝ, ∀ k, ‖u k - (t k)⁻¹ • v k‖ ≤ P := by
  -- Bound the inverse by the inverse of the positive lower endpoint.
  obtain ⟨U, hU⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  obtain ⟨V, hV⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
  refine ⟨U + a⁻¹ * V, fun k ↦ (norm_sub_le _ _).trans (add_le_add (hU _ (mem_range_self k)) ?_)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (ha.le.trans (ht k)))]
  exact mul_le_mul (inv_anti₀ ha (ht k)) (hV _ (mem_range_self k))
    (norm_nonneg _) (inv_nonneg.mpr ha.le)

end Moreau
