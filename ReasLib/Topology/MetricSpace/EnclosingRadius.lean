/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, sendov, Chengliang Tan
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Enclosing radius in pseudometric spaces

The enclosing radius is the infimum over centers of the supremum of distances
to a set. Nonempty compact sets in proper spaces have an attaining center,
which gives the closed-ball criterion for finite sets.
-/

public section

namespace Metric

variable {α : Type*} [PseudoMetricSpace α]

/-- The enclosing radius is the infimum over centers of the supremum of distances
to points of `Z`. For a nonempty finite set, each supremum is a maximum. -/
@[expose] noncomputable def enclosingRadius (Z : Set α) : ℝ :=
  sInf (Set.range (fun c : α ↦ sSup ((fun z : α ↦ dist z c) '' Z)))

/-- The supremum of distances from a center to a nonempty compact set is nonnegative. -/
private lemma supDistanceNonneg (Z : Set α) (hcompact : IsCompact Z)
    (hne : Z.Nonempty) (c : α) :
    0 ≤ sSup ((fun z : α ↦ dist z c) '' Z) := by
  -- Any point of the set supplies a nonnegative lower bound for the supremum.
  obtain ⟨z, hz⟩ := hne
  exact dist_nonneg.trans
    (le_csSup (hcompact.bddAbove_image (continuous_id.dist continuous_const).continuousOn)
      (Set.mem_image_of_mem (fun z ↦ dist z c) hz))

/-- The enclosing radius of a nonempty finite set is nonnegative. -/
theorem enclosingRadius_nonneg (Z : Set α) (hfinite : Z.Finite) (hne : Z.Nonempty) :
    0 ≤ enclosingRadius Z := by
  -- Every center has a nonnegative objective, so its infimum is nonnegative.
  obtain ⟨z, hz⟩ := hne
  refine le_csInf ⟨_, Set.mem_range_self z⟩ ?_
  rintro _ ⟨c, rfl⟩
  exact supDistanceNonneg Z hfinite.isCompact ⟨z, hz⟩ c

/-- In a proper pseudometric space, the supremum of distances to a nonempty compact
set tends to infinity as the center leaves compact sets. -/
private lemma tendstoSupDistanceCocompact [ProperSpace α] (Z : Set α)
    (hcompact : IsCompact Z) (hne : Z.Nonempty) :
    Filter.Tendsto (fun c : α ↦ sSup ((fun z : α ↦ dist z c) '' Z))
      (Filter.cocompact α) Filter.atTop := by
  -- The distance to a fixed point of the set bounds the objective from below.
  obtain ⟨z, hz⟩ := hne
  refine Filter.tendsto_atTop.2 fun r ↦
    ((tendsto_dist_left_cocompact_atTop z).eventually_ge_atTop r).mono ?_
  intro c hc
  exact hc.trans
    (le_csSup (hcompact.bddAbove_image (continuous_id.dist continuous_const).continuousOn)
      (Set.mem_image_of_mem (fun z ↦ dist z c) hz))

/-- A nonempty compact set in a proper pseudometric space has a center attaining
its enclosing radius. -/
theorem enclosingRadius_exists_center_of_isCompact [ProperSpace α] (Z : Set α)
    (hcompact : IsCompact Z) (hne : Z.Nonempty) :
    ∃ c : α, sSup ((fun z : α ↦ dist z c) '' Z) = enclosingRadius Z := by
  -- The continuous objective is coercive, hence has a global minimum.
  have hcontinuous : Continuous (fun c : α ↦ sSup ((fun z : α ↦ dist z c) '' Z)) :=
    hcompact.continuous_sSup (continuous_snd.dist continuous_fst)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨c, hc⟩ := hcontinuous.exists_forall_le' z
    ((tendstoSupDistanceCocompact Z hcompact ⟨z, hz⟩).eventually_ge_atTop _)
  refine ⟨c, le_antisymm ?_ ?_⟩
  · -- A global minimum is a lower bound for all values in the defining range.
    refine le_csInf ⟨_, Set.mem_range_self z⟩ ?_
    rintro _ ⟨d, rfl⟩
    exact hc d
  · -- Conversely, the infimum is bounded by the value at this center.
    refine csInf_le ?_ (Set.mem_range_self c)
    refine ⟨0, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact supDistanceNonneg Z hcompact ⟨z, hz⟩ d

/-- In a proper pseudometric space, a nonempty finite set has enclosing radius
at most `r` exactly when some closed ball of radius `r` contains it. -/
theorem enclosingRadius_le_iff [ProperSpace α] (Z : Set α) (hfinite : Z.Finite)
    (hne : Z.Nonempty) (r : ℝ) :
    enclosingRadius Z ≤ r ↔ ∃ c : α, Z ⊆ closedBall c r := by
  constructor
  · -- At an attaining center every distance is bounded by the radius.
    intro hr
    obtain ⟨c, hc⟩ := enclosingRadius_exists_center_of_isCompact Z hfinite.isCompact hne
    refine ⟨c, ?_⟩
    intro z hz
    rw [mem_closedBall]
    have hdist := le_csSup (hfinite.image (fun z ↦ dist z c)).bddAbove
      (Set.mem_image_of_mem (fun z ↦ dist z c) hz)
    exact hdist.trans (hc.trans_le hr)
  · -- A containing ball bounds one objective value, and hence the infimum.
    rintro ⟨c, hc⟩
    have hbound : BddBelow (Set.range (fun d : α ↦ sSup ((fun z : α ↦ dist z d) '' Z))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨d, rfl⟩
      exact supDistanceNonneg Z hfinite.isCompact hne d
    refine (csInf_le hbound (Set.mem_range_self c)).trans ?_
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall.mp (hc hz)

end Metric
