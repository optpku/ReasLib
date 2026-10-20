module
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Tactic.Recall
public import ReasLib.Analysis.Convex.IntrinsicInterior

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 3.7: a point lies in the intrinsic interior exactly when it belongs to the
set's affine span and some positive closed ball about it, intersected with that affine span,
is contained in the set. -/
#check (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset :
    ∀ {s : Set E} {x : E},
      x ∈ intrinsicInterior ℝ s ↔
        x ∈ affineSpan ℝ s ∧
          ∃ ε > 0, Metric.closedBall x ε ∩ affineSpan ℝ s ⊆ s)

end
