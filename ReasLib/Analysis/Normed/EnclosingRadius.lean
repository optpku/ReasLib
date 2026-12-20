/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, sendov, Chengliang Tan
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.MetricSpace.EnclosingRadius
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Enclosing radius in seminormed groups

The metric enclosing radius can be expressed using norms of differences.
For a four-point set containing zero, the inner supremum is a nested maximum.
-/

public section

namespace Metric

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The enclosing radius of `Z` is the infimum over centers of the supremum
of the norms of the differences from the center to points of `Z`. -/
theorem enclosingRadius_eq_inf_norm (Z : Set E) :
    enclosingRadius Z = sInf (Set.range (fun c : E ↦ sSup ((fun z : E ↦ ‖z - c‖) '' Z))) := by
  unfold enclosingRadius
  simp only [dist_eq_norm]

/-- In a proper seminormed additive commutative group, a nonempty finite set has
a center where the supremum of the norms of differences attains its enclosing radius. -/
theorem enclosingRadius_exists_center [ProperSpace E] (Z : Set E) (hfinite : Z.Finite)
    (hne : Z.Nonempty) :
    ∃ c : E, sSup ((fun z : E ↦ ‖z - c‖) '' Z) = enclosingRadius Z := by
  simpa only [dist_eq_norm] using
    enclosingRadius_exists_center_of_isCompact Z hfinite.isCompact hne

/-- The enclosing radius of zero and three other points, allowing repetitions,
is the infimum over centers of the maximum of the four distances. -/
theorem enclosingRadius_fourPoints (w2 w3 w4 : E) :
    enclosingRadius {0, w2, w3, w4} =
      sInf (Set.range (fun c : E ↦
        max ‖c‖ (max ‖w2 - c‖ (max ‖w3 - c‖ ‖w4 - c‖)))) := by
  -- Expand the finite supremum at each center; insertion also allows repeated points.
  have hmax (c : E) : sSup ((fun z : E ↦ ‖z - c‖) '' {0, w2, w3, w4}) =
      max ‖c‖ (max ‖w2 - c‖ (max ‖w3 - c‖ ‖w4 - c‖)) := by
    simp only [Set.image_insert_eq, Set.image_singleton, zero_sub, norm_neg]
    rw [csSup_insert (((Set.finite_singleton _).insert _).insert _).bddAbove
        (Set.insert_nonempty _ _),
      csSup_insert ((Set.finite_singleton _).insert _).bddAbove
        (Set.insert_nonempty _ _), csSup_pair]
  -- Pointwise equality identifies the ranges and their infima.
  rw [enclosingRadius_eq_inf_norm]
  simp only [hmax]

end Metric
