module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Real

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
