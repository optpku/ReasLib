/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Analysis.Normed.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Metric projection onto convex sets

A point `p ∈ C` is nearest to `x` in a convex set `C` exactly when
`⟪x - p, y - p⟫_ℝ ≤ 0` for every `y ∈ C`. Nearest points are unique when
they exist. A nonempty complete convex set admits a nearest point for every
input, including the case of a closed convex set in a real Hilbert space.

The projection is firmly nonexpansive, and both the projection and its
residual are nonexpansive. The projection stays constant on the ray from a
nearest point through the input. The file also defines the alternating
projection sequence for two nonempty closed convex sets and bounds the
decrease in squared distance from a single projection step.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 3, 5, 6, and 8.
-/

@[expose] public section

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Proof sketch: two points of `P[C] x` both realize the same infimum distance. The Hilbert-space
-- characterization `norm_eq_iInf_iff_real_inner_le_zero` turns each minimizing property into a
-- variational inequality. Evaluating these inequalities against the other point and combining them
-- forces the squared distance between the two points to be nonpositive, hence zero.
/-- For a convex set `C`, any two points in the projection set `P[C] x` coincide. -/
theorem eq_of_mem_projection_mapping {C : Set E} (hC_convex : Convex ℝ C) {x u v : E}
    (hu : u ∈ P[C] x) (hv : v ∈ P[C] x) : u = v := by
  have huC : u ∈ C := mem_of_mem_projection_mapping hu
  have hvC : v ∈ C := mem_of_mem_projection_mapping hv
  have hu_inner : ∀ w ∈ C, inner ℝ (x - u) (w - u) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex huC).1
      (norm_eq_iInf_of_mem_projection_mapping hu)
  have hv_inner : ∀ w ∈ C, inner ℝ (x - v) (w - v) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex hvC).1
      (norm_eq_iInf_of_mem_projection_mapping hv)
  have huv : inner ℝ (x - u) (v - u) ≤ 0 := hu_inner v hvC
  have hvu : inner ℝ (x - v) (u - v) ≤ 0 := hv_inner u huC
  have hnorm : ‖v - u‖ ^ (2 : ℕ) ≤ 0 := by
    calc
      ‖v - u‖ ^ (2 : ℕ) = inner ℝ (v - u) (v - u) := by
        rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ ((x - u) - (x - v)) (v - u) := by
        congr 1
        abel
      _ = inner ℝ (x - u) (v - u) - inner ℝ (x - v) (v - u) := by
        rw [inner_sub_left]
      _ ≤ 0 := by
        have hvu' : 0 ≤ inner ℝ (x - v) (v - u) := by
          have hvu'' : inner ℝ (x - v) (-(v - u)) ≤ 0 := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hvu
          rw [inner_neg_right] at hvu''
          linarith
        linarith
  have hzero : ‖v - u‖ = 0 := by
    nlinarith [sq_nonneg ‖v - u‖, hnorm]
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| by
    simpa [norm_sub_rev] using hzero

/-- For a convex set `C`, the projection set `P[C] x` is a subsingleton. -/
theorem projection_mapping_subsingleton
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) :
    (P[C] x).Subsingleton := by
  intro u hu v hv
  exact eq_of_mem_projection_mapping hC_convex hu hv

/-- For a convex set `C` and a point `u ∈ C`, membership in the projection set `P[C] x`
is equivalent to the variational inequality `inner ℝ (x - u) (y - u) ≤ 0` for every `y ∈ C`. -/
theorem mem_projection_mapping_iff_inner_le_zero
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) {u : E} (hu : u ∈ C) :
    u ∈ P[C] x ↔ ∀ y ∈ C, inner ℝ (x - u) (y - u) ≤ 0 := by
  constructor
  · intro hu_proj
    -- Convert projection membership into the canonical infimum characterization, then apply the
    -- Hilbert-space first-order criterion.
    exact (norm_eq_iInf_iff_real_inner_le_zero hC_convex hu).1
      (norm_eq_iInf_of_mem_projection_mapping hu_proj)
  · intro hu_inner
    -- The variational inequality recovers the infimum formula for `‖x - u‖`.
    have hu_eq_iInf : ‖x - u‖ = ⨅ z : C, ‖x - z‖ :=
      (norm_eq_iInf_iff_real_inner_le_zero hC_convex hu).2 hu_inner
    rw [mem_projection_mapping_iff, isMinOn_iff]
    constructor
    · exact hu
    · intro y hy
      -- The infimum over `C` is bounded below by `0`, so it is below each sampled distance.
      have h_bdd : BddBelow (Set.range fun z : C ↦ ‖x - z‖) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact norm_nonneg _
      have h_inf_le : (⨅ z : C, ‖x - z‖) ≤ ‖x - y‖ := by
        simpa using ciInf_le h_bdd ⟨y, hy⟩
      simpa [norm_sub_rev] using le_trans hu_eq_iInf.le h_inf_le

/-- If `p` and `q` are nearest points in a convex set `C` to `x` and `y`, respectively,
their squared distance is bounded by `inner ℝ (p - q) (x - y)`. -/
theorem norm_sq_le_inner_of_mem_projection_mapping {C : Set E} (hC : Convex ℝ C)
    {x y p q : E} (hp : p ∈ P[C] x) (hq : q ∈ P[C] y) :
    ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (x - y) := by
  have hpC := mem_of_mem_projection_mapping hp
  have hqC := mem_of_mem_projection_mapping hq
  have h₁ := (mem_projection_mapping_iff_inner_le_zero C hC x hpC).1 hp q hqC
  have h₂ := (mem_projection_mapping_iff_inner_le_zero C hC y hqC).1 hq p hpC
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_right, real_inner_comm (p - q) (x - p)] at h₁
  rw [real_inner_comm (p - q) (y - q)] at h₂
  have hdiff : x - y = (p - q) + (x - p) - (y - q) := by abel
  rw [hdiff, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

/-- For a convex set `C` and a point `u ∈ C`, the projection set `P[C] x` equals `{u}`
if and only if `inner ℝ (x - u) (y - u) ≤ 0` for every `y ∈ C`. -/
theorem projection_mapping_eq_singleton_iff_inner_le_zero
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) {u : E} (hu : u ∈ C) :
    P[C] x = {u} ↔ ∀ y ∈ C, inner ℝ (x - u) (y - u) ≤ 0 := by
  constructor
  · intro h
    -- Read the singleton identity as projection membership, then use the variational criterion.
    exact (mem_projection_mapping_iff_inner_le_zero C hC_convex x hu).1 (by simp [h])
  · intro hu_inner
    -- Recover projection membership from the variational inequality, then use uniqueness.
    have hu_proj : u ∈ P[C] x :=
      (mem_projection_mapping_iff_inner_le_zero C hC_convex x hu).2 hu_inner
    exact (projection_mapping_subsingleton C hC_convex x).eq_singleton_of_mem hu_proj

/-- The metric projection onto a nonempty closed convex subset of a complete real inner product
space, valued in the set itself. -/
noncomputable def metricProjection [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) : E → C :=
  fun x ↦
    let hp :=
      exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_closed.isComplete hC_convex x
    ⟨Classical.choose hp, (Classical.choose_spec hp).1⟩

/-- The metric projection onto a nonempty complete convex subset of a real inner product space,
valued in the set itself. -/
noncomputable def metricProjectionOfComplete (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) : E → C :=
  fun x ↦
    let hp := exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_complete hC_convex x
    ⟨Classical.choose hp, (Classical.choose_spec hp).1⟩

noncomputable section AlternatingProjection

variable [CompleteSpace E]

/-- For two nonempty closed convex sets, the alternating-projection sequence starts at a point
of the second set and repeatedly projects onto the first set and then the second set. -/
def alternating_projection_method (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
    (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
    (x0 : S₂) : ℕ → S₂
  | 0 => x0
  | k + 1 =>
      let xk :=
        alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
          hS₂_nonempty hS₂_closed hS₂_convex x0 k
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex (xk : E))

section

variable (S₁ S₂ : Set E)
variable (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (x0 : S₂)

/-- The alternating-projection sequence starts at the prescribed initial point in the second set. -/
theorem alternating_projection_method_zero :
    alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
      hS₂_nonempty hS₂_closed hS₂_convex x0 0 = x0 := by
  rfl

/-- Each successor of the alternating-projection sequence projects the preceding point onto the
first set and then onto the second set. -/
theorem alternating_projection_method_succ (k : ℕ) :
    alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
      hS₂_nonempty hS₂_closed hS₂_convex x0 (k + 1) =
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex
          (alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
            hS₂_nonempty hS₂_closed hS₂_convex x0 k : E)) := by
  rfl

end

end AlternatingProjection

section ProjectionData

variable [CompleteSpace E]

/-- The ambient-valued metric projection onto a nonempty closed convex subset of a complete real
inner product space. -/
noncomputable abbrev Set.ClosedConvex.projectionPoint (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) : E → E :=
  fun x ↦ (_root_.metricProjection C hC_nonempty hC_closed hC_convex x : E)

export Set.ClosedConvex (projectionPoint)

/-- The Euclidean nearest-point map onto a nonempty closed convex subset `C` of a
complete real inner product space, valued in the ambient space. -/
noncomputable def Set.closedConvexProjection (C : Set E) (hC_nonempty : C.Nonempty)
    (hC : Set.ClosedConvex C) : E → E :=
  projectionPoint C hC_nonempty hC.isClosed hC.convex

end ProjectionData

section ProjectionOfComplete

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

/-- The complete-subset metric projection realizes the minimum distance to the set. -/
theorem norm_sub_metricProjectionOfComplete_eq_iInf (x : E) :
    ‖x - (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E)‖ = ⨅ w : C, ‖x - w‖ := by
  -- Unfold the chosen minimizer and read off the minimizing equality from mathlib's existence
  -- theorem.
  simpa [metricProjectionOfComplete] using
    (Classical.choose_spec
      (exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_complete hC_convex x)).2

/-- The complete-subset metric projection satisfies the Hilbert-space variational inequality. -/
theorem inner_sub_metricProjectionOfComplete_le_zero (x w : E) (hw : w ∈ C) :
    inner ℝ (x - (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E)) (w - (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E)) ≤ 0 := by
  -- Convert the minimizing property into the standard real-inner-product optimality condition.
  exact
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).property).mp
      (norm_sub_metricProjectionOfComplete_eq_iInf C hC_nonempty hC_complete hC_convex x)
      w hw

/-- The distance from `x` to a nonempty complete convex set is realized by the complete-subset
metric projection. -/
theorem infDist_eq_dist_metricProjectionOfComplete (x : E) :
    infDist x C = dist x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
  -- Rewrite the infimum formula for `infDist` using the minimizing point selected above.
  rw [Metric.infDist_eq_iInf, dist_eq_norm]
  simpa [dist_eq_norm] using
    (norm_sub_metricProjectionOfComplete_eq_iInf C hC_nonempty hC_complete hC_convex x).symm

/-- The closed-set and complete-subset metric projections agree on a nonempty closed convex set
in a complete real inner product space. -/
theorem metricProjection_eq_metricProjectionOfComplete [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E) :
    metricProjection C hC_nonempty hC_closed hC_convex x =
      metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
  let p : C := metricProjection C hC_nonempty hC_closed hC_convex x
  let q : C := metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x
  have hp_eq_iInf : ‖x - (p : E)‖ = ⨅ w : C, ‖x - w‖ := by
    -- The closed-set projection is defined from the same minimizing existence theorem.
    simpa [metricProjection, p] using
      (Classical.choose_spec
        (exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_closed.isComplete hC_convex x)).2
  have hp_nonneg : 0 ≤ inner ℝ (x - (p : E)) ((p : E) - (q : E)) := by
    have hp_le :
        inner ℝ (x - (p : E)) ((q : E) - (p : E)) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hC_convex p.property).mp hp_eq_iInf (q : E) q.property
    have hqp : ((q : E) - (p : E)) = -((p : E) - (q : E)) := by
      abel_nf
    rw [hqp, inner_neg_right] at hp_le
    linarith
  have hq_le : inner ℝ (x - (q : E)) ((p : E) - (q : E)) ≤ 0 := by
    simpa [q] using
      inner_sub_metricProjectionOfComplete_le_zero
        C hC_nonempty hC_complete hC_convex x (p : E) p.property
  have hsq : ‖(p : E) - (q : E)‖ ^ (2 : ℕ) ≤ 0 := by
    -- Compare the two optimality inequalities to force the residual between the projections to
    -- vanish.
    have hq_expanded :
        inner ℝ (x - (p : E)) ((p : E) - (q : E)) + ‖(p : E) - (q : E)‖ ^ (2 : ℕ) ≤ 0 := by
      have hxq : x - (q : E) = (x - (p : E)) + ((p : E) - (q : E)) := by
        abel
      rw [hxq, inner_add_left, real_inner_self_eq_norm_sq] at hq_le
      exact hq_le
    nlinarith
  have hpq : (p : E) = (q : E) := by
    have hnorm : ‖(p : E) - (q : E)‖ = 0 := by
      nlinarith [hsq, norm_nonneg ((p : E) - (q : E))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  -- Equality in the ambient space gives equality in the subtype.
  exact Subtype.ext hpq

/-- The ambient-valued closed-set projection equals the complete-subset projection coerced to
the ambient space. -/
theorem projectionPoint_eq_metricProjectionOfComplete [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E) :
    projectionPoint C hC_nonempty hC_closed hC_convex x =
      (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) := by
  simpa [projectionPoint] using
    congrArg (fun z : C ↦ (z : E))
      (metricProjection_eq_metricProjectionOfComplete
        C hC_nonempty hC_complete hC_convex hC_closed x)

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The ambient-valued nearest-point projection onto a nonempty complete convex subset `X` of a
real inner product space sends `x` to the minimizer of `‖z - x‖` over `z ∈ X`. -/
noncomputable def nearestPointProjection
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) : F → F :=
  fun x ↦ (metricProjectionOfComplete X hX_nonempty hX_complete hX_convex x : F)

/-- The nearest-point projection of `x` onto `X` belongs to `X`. -/
@[simp] theorem nearestPointProjection_mem
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F) :
    nearestPointProjection X hX_nonempty hX_complete hX_convex x ∈ X :=
  (metricProjectionOfComplete X hX_nonempty hX_complete hX_convex x).property

/-- The nearest-point projection of `x` onto `X` belongs to `X` and attains the infimum
distance from `x` to points of `X`. -/
theorem nearestPointProjection_spec
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F) :
    nearestPointProjection X hX_nonempty hX_complete hX_convex x ∈ X ∧
      ‖x - nearestPointProjection X hX_nonempty hX_complete hX_convex x‖ =
        ⨅ z : X, ‖x - z‖ :=
  ⟨nearestPointProjection_mem X hX_nonempty hX_complete hX_convex x,
    norm_sub_metricProjectionOfComplete_eq_iInf X hX_nonempty hX_complete hX_convex x⟩

/-- If `p` is the nearest-point projection of `x` onto `X`, then the residual `x - p`
has nonpositive real inner product with `z - p` for every `z ∈ X`. -/
theorem real_inner_sub_nearestPointProjection_le_zero
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x z : F) (hz : z ∈ X) :
    inner ℝ
        (x - nearestPointProjection X hX_nonempty hX_complete hX_convex x)
        (z - nearestPointProjection X hX_nonempty hX_complete hX_convex x) ≤ 0 :=
  inner_sub_metricProjectionOfComplete_le_zero X hX_nonempty hX_complete hX_convex x z hz

/-- A point of `X` is fixed by the nearest-point projection onto `X`. -/
@[simp] theorem nearestPointProjection_eq_self
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) {x : F} (hx : x ∈ X) :
    nearestPointProjection X hX_nonempty hX_complete hX_convex x = x := by
  let projection := nearestPointProjection X hX_nonempty hX_complete hX_convex x
  have hinner_le :
      inner ℝ (x - projection) (x - projection) ≤ 0 := by
    simpa [projection] using
      real_inner_sub_nearestPointProjection_le_zero
        X hX_nonempty hX_complete hX_convex x x hx
  have hinner_nonneg :
      0 ≤ inner ℝ (x - projection) (x - projection) := by
    exact real_inner_self_nonneg
  have hsub_eq_zero : x - projection = 0 := by
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hinner_le hinner_nonneg)
  have hx_eq_projection : x = projection := sub_eq_zero.mp hsub_eq_zero
  exact hx_eq_projection.symm

/-- A point is fixed by the nearest-point projection onto `X` exactly when it belongs to `X`. -/
@[simp] theorem nearestPointProjection_eq_self_iff
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) {x : F} :
    nearestPointProjection X hX_nonempty hX_complete hX_convex x = x ↔ x ∈ X := by
  constructor
  · intro hx
    rw [← hx]
    exact nearestPointProjection_mem X hX_nonempty hX_complete hX_convex x
  · intro hx
    exact nearestPointProjection_eq_self X hX_nonempty hX_complete hX_convex hx

/-- Changing the proofs of nonemptiness, completeness, and convexity of `X` leaves its
nearest-point projection unchanged at each point. -/
theorem nearestPointProjection_congr
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (hX_nonempty' : X.Nonempty) (hX_complete' : IsComplete X)
    (hX_convex' : Convex ℝ X) (x : F) :
    nearestPointProjection X hX_nonempty hX_complete hX_convex x =
      nearestPointProjection X hX_nonempty' hX_complete' hX_convex' x := by
  have hh_nonempty : hX_nonempty = hX_nonempty' := Subsingleton.elim _ _
  have hh_complete : hX_complete = hX_complete' := Subsingleton.elim _ _
  have hh_convex : hX_convex = hX_convex' := Subsingleton.elim _ _
  cases hh_nonempty
  cases hh_complete
  cases hh_convex
  rfl

end ProjectionOfComplete

section Projection

variable [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

-- Proof sketch: unfold `metricProjection` as the chosen witness from
-- `exists_norm_eq_iInf_of_complete_convex`; the chosen point satisfies the defining minimization
-- property.
/-- The metric projection realizes the minimum distance to the set. -/
theorem norm_sub_metricProjection_eq_iInf (x : E) :
    ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ = ⨅ w : C, ‖x - w‖ := by
  -- Rewrite the closed-set projection through the complete-subset bridge.
  rw [projectionPoint_eq_metricProjectionOfComplete
      C hC_nonempty hC_closed.isComplete hC_convex hC_closed x]
  exact norm_sub_metricProjectionOfComplete_eq_iInf
    C hC_nonempty hC_closed.isComplete hC_convex x

/-- If `C` is a nonempty closed convex subset of a complete real inner product space,
then the projection set `P[C] x` is the singleton containing its canonical metric projection. -/
theorem projection_mapping_eq_singleton_of_nonempty_closed_convex
    (x : E) : P[C] x = {projectionPoint C hC_nonempty hC_closed hC_convex x} := by
  let p : C := metricProjection C hC_nonempty hC_closed hC_convex x
  have hp_eq_iInf : ‖x - p‖ = ⨅ z : C, ‖x - z‖ := by
    simpa [p] using norm_sub_metricProjection_eq_iInf C hC_nonempty hC_closed hC_convex x
  have hp_mem : projectionPoint C hC_nonempty hC_closed hC_convex x ∈ C := by
    change (p : E) ∈ C
    exact p.2
  have h_bdd : BddBelow (Set.range fun w : C ↦ ‖x - w‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  have hp_proj : (p : E) ∈ P[C] x := by
    rw [mem_projection_mapping_iff, isMinOn_iff]
    constructor
    · exact hp_mem
    · intro z hz
      have h_inf_le : (⨅ w : C, ‖x - w‖) ≤ ‖x - z‖ := by
        simpa using ciInf_le h_bdd ⟨z, hz⟩
      simpa [norm_sub_rev] using le_trans hp_eq_iInf.le h_inf_le
  exact (projection_mapping_subsingleton C hC_convex x).eq_singleton_of_mem hp_proj

-- Proof sketch: combine the minimizing property of `P_C x` from
-- `norm_sub_metricProjection_eq_iInf` with mathlib's Hilbert-space characterization
-- `norm_eq_iInf_iff_real_inner_le_zero`.
/-- The metric projection satisfies the Hilbert-space variational inequality. -/
theorem inner_sub_metricProjection_le_zero (x w : E) (hw : w ∈ C) :
    inner ℝ (x - projectionPoint C hC_nonempty hC_closed hC_convex x) (w - projectionPoint C hC_nonempty hC_closed hC_convex x) ≤ 0 := by
  -- The closed-set projection inherits the complete-subset optimality inequality by rewriting.
  rw [projectionPoint_eq_metricProjectionOfComplete
      C hC_nonempty hC_closed.isComplete hC_convex hC_closed x]
  exact inner_sub_metricProjectionOfComplete_le_zero
    C hC_nonempty hC_closed.isComplete hC_convex x w hw

-- Proof sketch: rewrite `Metric.infDist` as the infimum of `dist x y` over `y ∈ C`, then apply
-- `norm_sub_metricProjection_eq_iInf` and `dist_eq_norm`.
/-- The distance from `x` to a nonempty closed convex set is realized by the metric projection. -/
theorem infDist_eq_dist_metricProjection (x : E) :
    infDist x C = dist x (projectionPoint C hC_nonempty hC_closed hC_convex x) := by
  -- The closed-set distance formula is the complete-subset formula after rewriting the chosen
  -- point.
  rw [projectionPoint_eq_metricProjectionOfComplete
      C hC_nonempty hC_closed.isComplete hC_convex hC_closed x]
  exact infDist_eq_dist_metricProjectionOfComplete
    C hC_nonempty hC_closed.isComplete hC_convex x

/-- The metric projection onto a nonempty closed convex set in a complete real inner product
space is constant along the outward ray from the projection of a point through that point. -/
theorem metricProjection_add_smul_sub_metricProjection_eq (x : E) (lam : ℝ) (hlam : 0 ≤ lam) :
    projectionPoint C hC_nonempty hC_closed hC_convex
        (projectionPoint C hC_nonempty hC_closed hC_convex x +
          lam • (x - projectionPoint C hC_nonempty hC_closed hC_convex x)) =
      projectionPoint C hC_nonempty hC_closed hC_convex x := by
  let Pₛ := metricProjection C hC_nonempty hC_closed hC_convex
  let P : E → E := projectionPoint C hC_nonempty hC_closed hC_convex
  let y : E := P x + lam • (x - P x)
  have hPx : P x ∈ C := (Pₛ x).2
  have hy_Px : ∀ w ∈ C, inner ℝ (y - P x) (w - P x) ≤ 0 := by
    intro w hw
    have hx := inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex x w hw
    have hy : y - P x = lam • (x - P x) := by
      dsimp [y]
      abel
    rw [hy, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hlam hx
  have hPx_min : ‖y - P x‖ = ⨅ z : C, ‖y - z‖ :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex hPx).2 hy_Px
  have hPy_min : ‖y - P y‖ = ⨅ z : C, ‖y - z‖ := by
    simpa [y] using norm_sub_metricProjection_eq_iInf C hC_nonempty hC_closed hC_convex y
  have hPy : ∀ w ∈ C, inner ℝ (y - P y) (w - P y) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex (Pₛ y).2).1 hPy_min
  have h1 : inner ℝ (y - P y) (P x - P y) ≤ 0 := hPy (P x) hPx
  have h2 : inner ℝ (y - P x) (P y - P x) ≤ 0 := hy_Px (P y) (Pₛ y).2
  have hnorm : ‖P y - P x‖ ^ 2 ≤ 0 := by
    calc
      ‖P y - P x‖ ^ 2 = inner ℝ (P y - P x) (P y - P x) := by
        rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ ((y - P x) - (y - P y)) (P y - P x) := by
        congr 1
        abel
      _ = inner ℝ (y - P x) (P y - P x) - inner ℝ (y - P y) (P y - P x) := by
        rw [inner_sub_left]
      _ ≤ 0 := by
        have h1' : 0 ≤ inner ℝ (y - P y) (P y - P x) := by
          have h1'' : inner ℝ (y - P y) (-(P y - P x)) ≤ 0 := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
          rw [inner_neg_right] at h1''
          linarith
        linarith
  have hzero : ‖P y - P x‖ = 0 := by
    nlinarith [sq_nonneg ‖P y - P x‖, hnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)


end Projection

section PointProjectionFacts

variable [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

-- Proof sketch: `projectionPoint` is the ambient-space coercion of `metricProjection`, whose
-- values lie in `C` by construction.
/-- The point projection onto a nonempty closed convex set belongs to that set. -/
theorem Set.ClosedConvex.projectionPoint_mem (x : E) :
    projectionPoint C hC_nonempty hC_closed hC_convex x ∈ C := by
  -- `projectionPoint` is just the ambient coercion of the subtype-valued metric projection.
  simpa [projectionPoint] using
    (_root_.metricProjection C hC_nonempty hC_closed hC_convex x).property

export Set.ClosedConvex (projectionPoint_mem)

-- Proof sketch: apply `inner_sub_metricProjection_le_zero` at the feasible point `y` and the test
-- point `w = y`; the resulting inequality is `‖y - P_C(y)‖² ≤ 0`, so the residual must vanish.
/-- Points of a nonempty closed convex set are fixed by its point projection. -/
theorem projectionPoint_eq_self_of_mem {y : E} (hy : y ∈ C) :
    projectionPoint C hC_nonempty hC_closed hC_convex y = y := by
  have hsq : ‖y - projectionPoint C hC_nonempty hC_closed hC_convex y‖ ^ (2 : ℕ) ≤ 0 := by
    -- The variational inequality at a feasible point collapses to the squared residual.
    simpa [real_inner_self_eq_norm_sq] using
      inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex y y hy
  have hnorm : ‖y - projectionPoint C hC_nonempty hC_closed hC_convex y‖ = 0 := by
    nlinarith [hsq, norm_nonneg (y - projectionPoint C hC_nonempty hC_closed hC_convex y)]
  have hsub : y - projectionPoint C hC_nonempty hC_closed hC_convex y = 0 := norm_eq_zero.mp hnorm
  exact (sub_eq_zero.mp hsub).symm

/-- The subtype-valued metric projection fixes every point of its defining set. -/
theorem metricProjection_eq_self_of_mem {y : E} (hy : y ∈ C) :
    metricProjection C hC_nonempty hC_closed hC_convex y = ⟨y, hy⟩ := by
  apply Subtype.ext
  simpa [projectionPoint] using
    projectionPoint_eq_self_of_mem C hC_nonempty hC_closed hC_convex hy

-- Proof sketch: the norm-minimizing property of `metricProjection` immediately yields the
-- pointwise comparison `‖P_C(x) - x‖ ≤ ‖y - x‖` for every `y ∈ C`; monotonicity of squaring on
-- nonnegative reals then gives the half squared-distance minimizer formulation.
/-- The point projection onto a nonempty closed convex set minimizes the half squared-distance
objective over that set. -/
theorem projectionPoint_isMinOn (x : E) :
    IsMinOn (fun y ↦ ‖y - x‖ ^ (2 : ℕ) / 2) C
      (projectionPoint C hC_nonempty hC_closed hC_convex x) := by
  rw [isMinOn_iff]
  intro y hy
  -- Compare the chosen projection distance with the distance to an arbitrary feasible point.
  have hdist : dist x (projectionPoint C hC_nonempty hC_closed hC_convex x) ≤ dist x y := by
    rw [← infDist_eq_dist_metricProjection C hC_nonempty hC_closed hC_convex x]
    exact Metric.infDist_le_dist_of_mem hy
  have hnorm : ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm, dist_comm, norm_sub_rev] using hdist
  have hsq : ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ ^ (2 : ℕ) ≤ ‖y - x‖ ^ (2 : ℕ) := by
    nlinarith [hnorm, norm_nonneg (projectionPoint C hC_nonempty hC_closed hC_convex x - x), norm_nonneg (y - x)]
  nlinarith [hsq]

-- Proof sketch: the owner minimizer theorem gives one minimizing point, so any other feasible
-- minimizer has the same half squared-distance value. Since norms are nonnegative, equal squared
-- distances imply equal distances; uniqueness of the metric projection then identifies the point.
/-- Any feasible minimizer of the half squared-distance objective over a nonempty closed convex set
is the point projection onto that set. -/
theorem eq_projectionPoint_of_mem_isMinOn (x : E) {y : E} (hy : y ∈ C)
    (hmin : IsMinOn (fun z ↦ ‖z - x‖ ^ (2 : ℕ) / 2) C y) :
    y = projectionPoint C hC_nonempty hC_closed hC_convex x := by
  rw [isMinOn_iff] at hmin
  have hp : projectionPoint C hC_nonempty hC_closed hC_convex x ∈ C := projectionPoint_mem C hC_nonempty hC_closed hC_convex x
  have hy_le : ‖y - x‖ ^ (2 : ℕ) / 2 ≤ ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ ^ (2 : ℕ) / 2 := hmin (projectionPoint C hC_nonempty hC_closed hC_convex x) hp
  have hp_le : ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ ^ (2 : ℕ) / 2 ≤ ‖y - x‖ ^ (2 : ℕ) / 2 :=
    (isMinOn_iff.mp <|
      projectionPoint_isMinOn C hC_nonempty hC_closed hC_convex x) y hy
  have hnorm_eq : ‖x - y‖ = ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ := by
    have hsq_eq : ‖y - x‖ ^ (2 : ℕ) = ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ ^ (2 : ℕ) := by
      nlinarith [hy_le, hp_le]
    have hnorm_eq' : ‖y - x‖ = ‖projectionPoint C hC_nonempty hC_closed hC_convex x - x‖ := by
      nlinarith [hsq_eq, norm_nonneg (y - x), norm_nonneg (projectionPoint C hC_nonempty hC_closed hC_convex x - x)]
    simpa [norm_sub_rev] using hnorm_eq'
  have hy_eq_iInf : ‖x - y‖ = ⨅ w : C, ‖x - w‖ := by
    calc
      ‖x - y‖ = ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ := hnorm_eq
      _ = ⨅ w : C, ‖x - w‖ := norm_sub_metricProjection_eq_iInf C hC_nonempty hC_closed hC_convex x
  have hy_nonneg : 0 ≤ inner ℝ (x - y) (y - projectionPoint C hC_nonempty hC_closed hC_convex x) := by
    have hy_opt :
        inner ℝ (x - y) (projectionPoint C hC_nonempty hC_closed hC_convex x - y) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hC_convex hy).mp hy_eq_iInf (projectionPoint C hC_nonempty hC_closed hC_convex x) hp
    have hpy : projectionPoint C hC_nonempty hC_closed hC_convex x - y = -(y - projectionPoint C hC_nonempty hC_closed hC_convex x) := by
      abel_nf
    rw [hpy, inner_neg_right] at hy_opt
    linarith
  have hp_opt : inner ℝ (x - projectionPoint C hC_nonempty hC_closed hC_convex x) (y - projectionPoint C hC_nonempty hC_closed hC_convex x) ≤ 0 := by
    simpa using inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex x y hy
  have hsq : ‖y - projectionPoint C hC_nonempty hC_closed hC_convex x‖ ^ (2 : ℕ) ≤ 0 := by
    -- The two optimality conditions force the residual `y - P_C(x)` to vanish.
    have hp_expanded :
        inner ℝ (x - y) (y - projectionPoint C hC_nonempty hC_closed hC_convex x) + ‖y - projectionPoint C hC_nonempty hC_closed hC_convex x‖ ^ (2 : ℕ) ≤ 0 := by
      have hxy : x - projectionPoint C hC_nonempty hC_closed hC_convex x = (x - y) + (y - projectionPoint C hC_nonempty hC_closed hC_convex x) := by
        abel
      rw [hxy, inner_add_left, real_inner_self_eq_norm_sq] at hp_opt
      exact hp_opt
    nlinarith
  have hnorm : ‖y - projectionPoint C hC_nonempty hC_closed hC_convex x‖ = 0 := by
    nlinarith [hsq, norm_nonneg (y - projectionPoint C hC_nonempty hC_closed hC_convex x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The point projection onto a nonempty closed convex set in a complete real inner product
space is firmly nonexpansive. -/
theorem metricProjection_firmly_nonexpansive (v w : E) :
    inner ℝ (projectionPoint C hC_nonempty hC_closed hC_convex v - projectionPoint C hC_nonempty hC_closed hC_convex w) (v - w) ≥ ‖projectionPoint C hC_nonempty hC_closed hC_convex v - projectionPoint C hC_nonempty hC_closed hC_convex w‖ ^ 2 := by
  let p := projectionPoint C hC_nonempty hC_closed hC_convex v
  let q := projectionPoint C hC_nonempty hC_closed hC_convex w
  have hp : p ∈ C := by
    simpa [p] using projectionPoint_mem C hC_nonempty hC_closed hC_convex v
  have hq : q ∈ C := by
    simpa [q] using projectionPoint_mem C hC_nonempty hC_closed hC_convex w
  have hv : inner ℝ (v - p) (q - p) ≤ 0 := by
    -- The variational inequality at `v` is tested against the feasible point `q = P_C(w)`.
    simpa [p, q] using
      inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex v q hq
  have hw : inner ℝ (w - q) (p - q) ≤ 0 := by
    -- The symmetric variational inequality at `w` is tested against `p = P_C(v)`.
    simpa [p, q] using
      inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex w p hp
  have hv' : 0 ≤ inner ℝ (p - q) (v - p) := by
    -- Rewrite the first inequality so both terms involve the same residual `p - q`.
    have hneg : inner ℝ (v - p) (-(p - q)) ≤ 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hv
    rw [inner_neg_right] at hneg
    have hcomm : 0 ≤ inner ℝ (v - p) (p - q) := by
      linarith
    rwa [real_inner_comm] at hcomm
  have hw' : inner ℝ (p - q) (w - q) ≤ 0 := by
    rwa [real_inner_comm] at hw
  have hsum : 0 ≤ inner ℝ (p - q) ((v - p) - (w - q)) := by
    -- Adding the two optimality inequalities yields the nonnegative residual pairing.
    rw [inner_sub_right]
    linarith
  have hdiff : (v - p) - (w - q) = (v - w) - (p - q) := by
    abel
  have hrewrite :
      inner ℝ (p - q) ((v - p) - (w - q)) =
        inner ℝ (p - q) (v - w) - ‖p - q‖ ^ 2 := by
    -- Normalize the residual pairing to the firm nonexpansiveness gap.
    rw [hdiff, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [hsum, hrewrite]

/-- The distance between two point projections onto a nonempty closed convex set is at most
the distance between the original points. -/
lemma projectionPoint_norm_sub_le (x y : E) :
    ‖projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y‖ ≤ ‖x - y‖ := by
  have hfirm :
      ‖projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y‖ ^ 2 ≤ inner ℝ (projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y) (x - y) := by
    simpa using
      metricProjection_firmly_nonexpansive C hC_nonempty hC_closed hC_convex x y
  have hcs : inner ℝ (projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y) (x - y) ≤ ‖projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y‖ * ‖x - y‖ := by
    -- Cauchy-Schwarz controls the firm nonexpansiveness inner product from above.
    exact real_inner_le_norm _ _
  -- The quadratic bound reduces to the claimed linear norm estimate.
  nlinarith [hfirm, hcs, norm_nonneg (projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y), norm_nonneg (x - y)]

-- Proof sketch: combine firm nonexpansiveness with Cauchy-Schwarz:
-- `‖P_C(v) - P_C(w)‖ ^ 2 ≤ ⟪P_C(v) - P_C(w), v - w⟫ ≤ ‖P_C(v) - P_C(w)‖ * ‖v - w‖`, then
-- divide by `‖P_C(v) - P_C(w)‖` in the nontrivial case, and package the conclusion in the
-- canonical `LipschitzWith 1` form.
/-- The point projection onto a nonempty closed convex set in a complete real inner product
space is Lipschitz with constant one. -/
theorem metricProjection_nonexpansive :
    LipschitzWith 1 (projectionPoint C hC_nonempty hC_closed hC_convex) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  -- Package the pointwise norm estimate in the canonical metric formulation.
  simpa [dist_eq_norm] using
    projectionPoint_norm_sub_le C hC_nonempty hC_closed hC_convex x y

-- Write the residual difference as `(x - y) - (P_C(x) - P_C(y))`, expand its squared
-- norm, and use firm nonexpansiveness to bound the cross term.
/-- For a nonempty closed convex set in a complete real inner product space, the projection
residual `x ↦ x - P_C(x)` is nonexpansive. -/
theorem half_sq_infDist_sub_metricProjection_nonexpansive (x y : E) :
    ‖(x - projectionPoint C hC_nonempty hC_closed hC_convex x) - (y - projectionPoint C hC_nonempty hC_closed hC_convex y)‖ ≤ ‖x - y‖ := by
  let p := projectionPoint C hC_nonempty hC_closed hC_convex x - projectionPoint C hC_nonempty hC_closed hC_convex y
  have hfirm : ‖p‖ ^ 2 ≤ inner ℝ p (x - y) := by
    simpa [p] using
      metricProjection_firmly_nonexpansive C hC_nonempty hC_closed hC_convex x y
  have hsq : ‖(x - y) - p‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) p + ‖p‖ ^ 2 :=
    norm_sub_sq_real (x - y) p
  have hsq_le : ‖(x - y) - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [real_inner_comm] at hfirm
    nlinarith [hsq, hfirm]
  have habs : |‖(x - y) - p‖| ≤ |‖x - y‖| := (sq_le_sq).1 hsq_le
  convert habs using 1 <;> simp [p, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]


/-- The projection residual of a nonempty closed convex set in a complete real inner product
space is Lipschitz with constant one. -/
theorem metricProjection_residual_nonexpansive :
    LipschitzWith 1 (fun x ↦ x - projectionPoint C hC_nonempty hC_closed hC_convex x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [dist_eq_norm] using
    half_sq_infDist_sub_metricProjection_nonexpansive C hC_nonempty hC_closed hC_convex x y

end PointProjectionFacts

section SquaredDistanceDescent

variable [CompleteSpace E]

/-- One metric-projection step decreases the squared distance to each
point of the set by at least the squared distance from the current point to the set. -/
lemma metricProjection_sqdist_drop_le {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    {x y : E} (hy : y ∈ C) :
    dist (metricProjection C hC_nonempty hC_closed hC_convex x : E) y ^ (2 : ℕ) +
        infDist x C ^ (2 : ℕ) ≤
      dist x y ^ (2 : ℕ) := by
  let p : E := metricProjection C hC_nonempty hC_closed hC_convex x
  have hy_proj :
      (metricProjection C hC_nonempty hC_closed hC_convex y : E) = y :=
    by
      simpa [projectionPoint] using
        projectionPoint_eq_self_of_mem C hC_nonempty hC_closed hC_convex hy
  have hfirm :
      inner ℝ (p - y) (x - y) ≥ ‖p - y‖ ^ (2 : ℕ) := by
    -- Firm nonexpansiveness becomes a one-sided inner-product control after fixing `y`.
    simpa [p, hy_proj] using
      metricProjection_firmly_nonexpansive C hC_nonempty hC_closed hC_convex x y
  have hinner_nonneg : 0 ≤ inner ℝ (p - y) (x - p) := by
    -- Rewriting `x - y` as `(p - y) + (x - p)` isolates the nonnegative cross term.
    have hrewrite :
        inner ℝ (p - y) (x - y) = ‖p - y‖ ^ (2 : ℕ) + inner ℝ (p - y) (x - p) := by
      calc
        inner ℝ (p - y) (x - y)
            = inner ℝ (p - y) ((p - y) + (x - p)) := by
                congr 2
                abel
        _ = inner ℝ (p - y) (p - y) + inner ℝ (p - y) (x - p) := by
              rw [inner_add_right]
        _ = ‖p - y‖ ^ (2 : ℕ) + inner ℝ (p - y) (x - p) := by
              rw [real_inner_self_eq_norm_sq]
    nlinarith [hfirm, hrewrite]
  have hnorm_expand :
      dist x y ^ (2 : ℕ) =
        dist p y ^ (2 : ℕ) + 2 * inner ℝ (p - y) (x - p) + dist x p ^ (2 : ℕ) := by
    -- The norm-square expansion of `x - y = (p - y) + (x - p)` exposes the same cross term.
    calc
      dist x y ^ (2 : ℕ) = ‖(p - y) + (x - p)‖ ^ (2 : ℕ) := by
        rw [dist_eq_norm]
        congr 1
        abel
      _ = ‖p - y‖ ^ (2 : ℕ) + 2 * inner ℝ (p - y) (x - p) + ‖x - p‖ ^ (2 : ℕ) := by
        rw [norm_add_sq_real]
      _ = dist p y ^ (2 : ℕ) + 2 * inner ℝ (p - y) (x - p) + dist x p ^ (2 : ℕ) := by
        simp [dist_eq_norm]
  have hsq :
      dist p y ^ (2 : ℕ) + dist x p ^ (2 : ℕ) ≤ dist x y ^ (2 : ℕ) := by
    nlinarith [hinner_nonneg, hnorm_expand]
  have hinf : infDist x C = dist x p := by
    simpa [p] using
      infDist_eq_dist_metricProjection C hC_nonempty hC_closed hC_convex x
  simpa [p, hinf] using hsq

/-- If `p` is the metric projection of `x` onto a nonempty closed convex set, then
`x - y` is the sum of `p - y` and the projection residual `x - p`. -/
theorem metricProjection_sqdist_drop_le._abel_1_1 {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    {x y : E} :
    x - y =
      (metricProjection C hC_nonempty hC_closed hC_convex x : E) - y +
        (x - (metricProjection C hC_nonempty hC_closed hC_convex x : E)) := by
  exact (sub_add_sub_cancel x
    (metricProjection C hC_nonempty hC_closed hC_convex x : E) y).symm.trans
      (add_comm _ _)

end SquaredDistanceDescent

end

section ProjectionRay

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

/-- Points on a nonnegative ray from the metric projection retain that projection onto a complete convex set. -/
theorem metricProjection_eq_along_projection_ray
    (x : E) (t : ℝ) (ht : 0 ≤ t) :
    metricProjectionOfComplete C hC_nonempty hC_complete hC_convex ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) + t • (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)) = metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
  let y : E := (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) + t • (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)
  have hPx : (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) ∈ C := (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).2
  -- The projection inequality at `x` transfers to every point on the projection ray.
  have hy_Px : ∀ w ∈ C, inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (w - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) ≤ 0 := by
    intro w hw
    have hx :=
      inner_sub_metricProjectionOfComplete_le_zero
        C hC_nonempty hC_complete hC_convex x w hw
    have hy : y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x = t • (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
      dsimp [y]
      abel
    rw [hy, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht hx
  have hPx_min : ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ = ⨅ z : C, ‖y - z‖ :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex hPx).2 hy_Px
  have hPy_min : ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ = ⨅ z : C, ‖y - z‖ := by
    simpa [y] using
      norm_sub_metricProjectionOfComplete_eq_iInf C hC_nonempty hC_complete hC_convex y
  have hPy : ∀ w ∈ C, inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (w - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_convex (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y).2).1 hPy_min
  have h1 : inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) ≤ 0 := hPy (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) hPx
  have h2 : inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) ≤ 0 := hy_Px (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y).2
  -- Comparing the two variational inequalities forces the projection points to coincide.
  have hnorm : ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ ^ 2 ≤ 0 := by
    calc
      ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ ^ 2 = inner ℝ ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
        rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ ((y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) - (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y)) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
        congr 1
        abel
      _ = inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) - inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
        rw [inner_sub_left]
      _ ≤ 0 := by
        have h1' : 0 ≤ inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
          have h1'' : inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (-(((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x))) ≤ 0 := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
          rw [inner_neg_right] at h1''
          linarith
        linarith
  have hzero : ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ = 0 := by
    nlinarith [sq_nonneg ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖, hnorm]
  apply Subtype.ext
  exact sub_eq_zero.mp <| norm_eq_zero.mp hzero

/-- The complete metric projection belongs to the set-valued projection mapping onto `C`. -/
lemma metricProjection_mem_projection_mapping (x : E) :
    (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) ∈ P[C] x := by
  rw [mem_projection_mapping_iff, isMinOn_iff]
  constructor
  · exact (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).2
  · intro z hz
    -- Compare the chosen projection distance with the ambient infimum over `C`.
    have h_bdd : BddBelow (Set.range fun w : C ↦ ‖x - w‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
    have h_inf_le : (⨅ w : C, ‖x - w‖) ≤ ‖x - z‖ := by
      simpa using ciInf_le h_bdd ⟨z, hz⟩
    have hproj :
        ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ =
          ⨅ w : C, ‖x - w‖ :=
      norm_sub_metricProjectionOfComplete_eq_iInf C hC_nonempty hC_complete hC_convex x
    simpa [norm_sub_rev] using le_trans hproj.le h_inf_le

/-- A point of `C` at the same distance from `x` as the complete metric projection
coincides with that projection. -/
lemma metricProjection_eq_of_norm_eq_norm_sub_metricProjection
    (x c : E) (hc : c ∈ C)
    (hcmin : ‖x - c‖ = ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖) :
    c = (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) := by
  have hp_proj :
      (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) ∈ P[C] x :=
    metricProjection_mem_projection_mapping
      (C := C) (hC_nonempty := hC_nonempty) (hC_complete := hC_complete)
      (hC_convex := hC_convex) x
  have hc_proj : c ∈ P[C] x := by
    rw [mem_projection_mapping_iff, isMinOn_iff]
    constructor
    · exact hc
    · intro z hz
      have hp_min :
          IsMinOn (fun w ↦ ‖w - x‖) C (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) :=
        (mem_projection_mapping_iff.mp hp_proj).2
      have hp_le :
          ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) - x‖ ≤
            ‖z - x‖ :=
        (isMinOn_iff.mp hp_min) z hz
      have hcmin' :
          ‖c - x‖ = ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) - x‖ := by
        simpa [norm_sub_rev] using hcmin
      calc
        ‖c - x‖ = ‖(metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) - x‖ :=
          hcmin'
        _ ≤ ‖z - x‖ := hp_le
  -- Convex projection sets are subsingletons, so the two minimizing points agree.
  exact eq_of_mem_projection_mapping hC_convex hc_proj hp_proj


end ProjectionRay

section ClosedConvexProjection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A feasible minimizer of the distance to `f` on a closed convex set satisfies the
projection variational inequality against every point of the set. -/
theorem Set.ClosedConvex.inner_le_zero_of_isMinOn (C : Set H) (hC : Set.ClosedConvex C)
    (f y : H) (hy : y ∈ C) (hymin : IsMinOn (fun v ↦ ‖f - v‖) C y) :
    ∀ w ∈ C, inner ℝ (f - y) (w - y) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hC.convex hy).mp (IsMinOn.iInf_eq hy hymin).symm

variable [CompleteSpace H]

namespace Set

variable (C : Set H) (hC_nonempty : C.Nonempty) (hC : ClosedConvex C)

/-- Evaluating the Euclidean projection at `f` gives the minimizer chosen from
`exists_norm_eq_iInf_of_complete_convex`. -/
theorem closedConvexProjection_apply (f : H) :
    closedConvexProjection C hC_nonempty hC f =
      Classical.choose
        (exists_norm_eq_iInf_of_complete_convex hC_nonempty hC.isClosed.isComplete hC.convex f) :=
  rfl

/-- The Euclidean projection of `f` onto `C` lies in `C`. -/
theorem closedConvexProjection_mem (f : H) :
    closedConvexProjection C hC_nonempty hC f ∈ C :=
  projectionPoint_mem C hC_nonempty hC.isClosed hC.convex f

/-- The Euclidean projection of `f` onto `C` minimizes `v ↦ ‖f - v‖` on `C`. -/
theorem isMinOn_closedConvexProjection (f : H) :
    IsMinOn (fun v ↦ ‖f - v‖) C (closedConvexProjection C hC_nonempty hC f) := by
  have hsingleton : P[C] f = {closedConvexProjection C hC_nonempty hC f} :=
    projection_mapping_eq_singleton_of_nonempty_closed_convex C hC_nonempty hC.isClosed hC.convex f
  have hp : closedConvexProjection C hC_nonempty hC f ∈ P[C] f := by
    rw [hsingleton]
    exact mem_singleton _
  simpa only [norm_sub_rev f] using (mem_projection_mapping_iff.mp hp).2

/-- The Euclidean projection of `f` onto `C` belongs to `C` and minimizes the distance to `f`. -/
theorem closedConvexProjection_spec (f : H) :
    closedConvexProjection C hC_nonempty hC f ∈ C ∧
      IsMinOn (fun v ↦ ‖f - v‖) C (closedConvexProjection C hC_nonempty hC f) :=
  ⟨closedConvexProjection_mem C hC_nonempty hC f, isMinOn_closedConvexProjection C hC_nonempty hC f⟩

/-- The distance from `f` to its Euclidean projection onto `C` realizes the infimum over `C`. -/
theorem norm_sub_closedConvexProjection_eq_iInf (f : H) :
    ‖f - closedConvexProjection C hC_nonempty hC f‖ = ⨅ w : C, ‖f - w‖ :=
  norm_sub_metricProjection_eq_iInf C hC_nonempty hC.isClosed hC.convex f

/-- The Euclidean projection satisfies the real inner product variational inequality
against every feasible test point. -/
theorem inner_sub_closedConvexProjection_le_zero (f w : H) (hw : w ∈ C) :
    inner ℝ (f - closedConvexProjection C hC_nonempty hC f)
      (w - closedConvexProjection C hC_nonempty hC f) ≤ 0 :=
  inner_sub_metricProjection_le_zero C hC_nonempty hC.isClosed hC.convex f w hw

/-- The Euclidean projection onto `C` is nonexpansive. -/
theorem norm_closedConvexProjection_sub_le (f g : H) :
    ‖closedConvexProjection C hC_nonempty hC f - closedConvexProjection C hC_nonempty hC g‖ ≤
      ‖f - g‖ :=
  projectionPoint_norm_sub_le C hC_nonempty hC.isClosed hC.convex f g

/-- A feasible point is fixed by its Euclidean projection. -/
theorem closedConvexProjection_eq_self_of_mem {f : H} (hf : f ∈ C) :
    closedConvexProjection C hC_nonempty hC f = f :=
  projectionPoint_eq_self_of_mem C hC_nonempty hC.isClosed hC.convex hf

end Set

variable (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C)

/-- Any feasible minimizer of the distance to `f` agrees with the Euclidean projection of `f`. -/
theorem EuclideanProjection.eq_proj_of_mem_of_isMinOn (f y : H) (hy : y ∈ C)
    (hymin : IsMinOn (fun v ↦ ‖f - v‖) C y) :
    Set.closedConvexProjection C hC_nonempty hC f = y := by
  have hyproj : y ∈ P[C] f :=
    mem_projection_mapping_iff.mpr ⟨hy, by simpa only [norm_sub_rev f] using hymin⟩
  have hsingleton : P[C] f = {Set.closedConvexProjection C hC_nonempty hC f} :=
    projection_mapping_eq_singleton_of_nonempty_closed_convex C hC_nonempty hC.isClosed hC.convex f
  rw [hsingleton, Set.mem_singleton_iff] at hyproj
  exact hyproj.symm

/-- The Euclidean projection onto a nonempty closed convex set is continuous. -/
theorem EuclideanProjection.continuous_proj :
    Continuous (Set.closedConvexProjection C hC_nonempty hC) :=
  (metricProjection_nonexpansive C hC_nonempty hC.isClosed hC.convex).continuous

end ClosedConvexProjection

/-- For each `f`, there is a unique point of a nonempty closed convex set `C` minimizing the
distance to `f` in a complete real inner product space. -/
theorem Set.existsUnique_isMinOn_norm_sub {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (C : Set H) (hC_nonempty : C.Nonempty)
    (hC : Set.ClosedConvex C) (f : H) :
    ∃! y, y ∈ C ∧ IsMinOn (fun v ↦ ‖f - v‖) C y := by
  refine ⟨Set.closedConvexProjection C hC_nonempty hC f,
    Set.closedConvexProjection_spec C hC_nonempty hC f, ?_⟩
  intro y hy
  exact (EuclideanProjection.eq_proj_of_mem_of_isMinOn C hC_nonempty hC f y hy.1 hy.2).symm

/-- For every point `y` in a complete real inner product space, a nonempty closed convex set
`S` contains a unique point whose distance to `y` equals the infimum of the distances over
`S`. -/
theorem Set.existsUnique_norm_sub_eq_iInf {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : Set F) (hS_nonempty : S.Nonempty) (hS_closed : IsClosed S) (hS_convex : Convex ℝ S)
    (y : F) :
    ∃! xbar : F, xbar ∈ S ∧ ‖y - xbar‖ = ⨅ x : S, ‖y - x‖ := by
  have hS : Set.ClosedConvex S := Set.closedConvex_iff.mpr ⟨hS_closed, hS_convex⟩
  refine (existsUnique_congr ?_).mp (Set.existsUnique_isMinOn_norm_sub S hS_nonempty hS y)
  intro xbar
  constructor
  · rintro ⟨hxbar, hmin⟩
    exact ⟨hxbar, (IsMinOn.iInf_eq hxbar hmin).symm⟩
  · rintro ⟨hxbar, hEq⟩
    refine ⟨hxbar, isMinOn_iff.mpr ?_⟩
    intro x hx
    have hLower : BddBelow (Set.range (fun z : S ↦ ‖y - z‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact norm_nonneg _
    calc
      ‖y - xbar‖ = ⨅ z : S, ‖y - z‖ := hEq
      _ ≤ ‖y - x‖ := ciInf_le hLower ⟨x, hx⟩
