/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Interiors under translation

Translation by a fixed vector in a finite-dimensional real coordinate space is a
homeomorphism. The interior of the preimage of a set under this translation is the
preimage of the interior. Thus a point lies in the interior of the translated
preimage exactly when its translate lies in the interior of the original set.
-/

public section

variable {q : ℕ}

/-- Translation by `f` carries the interior of `{r | f + r ∈ B}` onto the interior of `B`. -/
lemma memInterior_setOf_add_mem_iff
    (B : Set (Fin q → ℝ)) (f r : (Fin q → ℝ)) :
    r ∈ interior {s : (Fin q → ℝ) | f + s ∈ B} ↔ f + r ∈ interior B := by
  -- Rewrite the translated set as the preimage under the additive homeomorphism `x ↦ f + x`.
  simpa [Set.preimage] using
    show r ∈ interior ((Homeomorph.addLeft f) ⁻¹' B) ↔
        r ∈ (Homeomorph.addLeft f) ⁻¹' interior B by
      rw [← (Homeomorph.addLeft f).preimage_interior B]
