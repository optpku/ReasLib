/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator

/-!
# Indicators of intersections

For a nonempty family of sets, the extended-real indicator of the
intersection is the pointwise supremum of the individual indicators.
The supremum is zero at a point belonging to every set and is
`⊤` as soon as the point is excluded by one member of the family.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

/-- Pointwise supremum of indicator functions is the indicator of the intersection. -/
lemma sSup_range_extendedIndicator_eq_extendedIndicator_iInter
    {α : Type*} {ι : Sort _} [Nonempty ι] (C : ι → Set α) :
    (fun x ↦ sSup (Set.range fun i ↦ extendedIndicator (C i) x)) =
      extendedIndicator (⋂ i, C i) := by
  classical
  funext x
  by_cases hx : x ∈ ⋂ i, C i
  · have hle :
        sSup (Set.range fun i ↦ extendedIndicator (C i) x) ≤ (0 : EReal) := by
      refine sSup_le ?_
      intro z hz
      rcases hz with ⟨i, rfl⟩
      have hx_i : x ∈ C i := (Set.mem_iInter.mp hx i)
      simp [extendedIndicator, hx_i]
    have hge :
        (0 : EReal) ≤ sSup (Set.range fun i ↦ extendedIndicator (C i) x) := by
      rcases (inferInstance : Nonempty ι) with ⟨i0⟩
      have hx_i0 : x ∈ C i0 := (Set.mem_iInter.mp hx i0)
      have hmem :
          extendedIndicator (C i0) x ∈
            Set.range fun i ↦ extendedIndicator (C i) x := ⟨i0, rfl⟩
      have hle' : (0 : EReal) ≤ extendedIndicator (C i0) x := by
        simp [extendedIndicator, hx_i0]
      exact le_trans hle' (le_sSup hmem)
    have hsup :
        sSup (Set.range fun i ↦ extendedIndicator (C i) x) = (0 : EReal) :=
      le_antisymm hle hge
    simpa only [extendedIndicator_of_mem hx] using hsup
  · have hx' : ∃ i, x ∉ C i := by
      by_contra h'
      have hforall : ∀ i, x ∈ C i := by
        intro i
        by_contra hx_i
        exact h' ⟨i, hx_i⟩
      exact hx (Set.mem_iInter.mpr hforall)
    rcases hx' with ⟨i0, hx_i0⟩
    have hmem :
        extendedIndicator (C i0) x ∈
          Set.range fun i ↦ extendedIndicator (C i) x := ⟨i0, rfl⟩
    have htop : extendedIndicator (C i0) x = (⊤ : EReal) := by
      simp [extendedIndicator, hx_i0]
    have hge :
        (⊤ : EReal) ≤ sSup (Set.range fun i ↦ extendedIndicator (C i) x) := by
      simpa [htop] using (le_sSup hmem)
    have hsup :
        sSup (Set.range fun i ↦ extendedIndicator (C i) x) = (⊤ : EReal) :=
      le_antisymm le_top hge
    simpa only [extendedIndicator_of_not_mem hx] using hsup
