/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Topology
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Recession directions and relative interiors

In finite dimension, rays in a recession direction stay in the intrinsic
interior when started there. A nonempty convex set in Euclidean space has the
same recession cone for its relative interior and its closure. Membership in
that cone can be tested by following a single ray from a relative-interior
point and checking that all its positive points belong to the original set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension, every nonnegative ray in a recession direction of a convex set
stays in its intrinsic interior when started at a point of that interior. -/
theorem ri_ray_mem {C : Set E} (hCconv : Convex ℝ C)
    {y : E} (hy : y ∈ Set.rayRecessionCone ℝ C)
    {x : E} (hx : x ∈ intrinsicInterior ℝ C) :
    ∀ t : ℝ, 0 ≤ t → x + t • y ∈ intrinsicInterior ℝ C := by
  intro t ht
  have hxC : x ∈ C := intrinsicInterior_subset hx
  have htp1 : 0 ≤ t + 1 := by linarith
  have hx1C : x + (t + 1) • y ∈ C := Set.mem_rayRecessionCone_iff.mp hy hxC (t + 1) htp1
  have hx1cl : x + (t + 1) • y ∈ closure C :=
    subset_closure hx1C
  let α : ℝ := t / (t + 1)
  have hα0 : 0 ≤ α := by
    have hden : 0 ≤ t + 1 := by linarith
    dsimp [α]
    exact div_nonneg ht hden
  have hα1 : α < 1 := by
    have hden : 0 < t + 1 := by linarith
    have h : t < t + 1 := by linarith
    have h' : t / (t + 1) < 1 := (div_lt_one hden).2 h
    simpa [α] using h'
  have hcomb :
      (1 - α) • x + α • (x + (t + 1) • y) = x + t • y := by
    have hden : (t + 1) ≠ 0 := by linarith
    have hmul : α * (t + 1) = t := by
      dsimp [α]
      field_simp [hden]
    have hxadd : (1 - α) • x + α • x = x := by
      calc
        (1 - α) • x + α • x = ((1 - α) + α) • x := by
          simpa using (add_smul (1 - α) α x).symm
        _ = x := by simp
    calc
      (1 - α) • x + α • (x + (t + 1) • y)
          = (1 - α) • x + (α • x + α • ((t + 1) • y)) := by
              simp [smul_add]
      _ = ((1 - α) • x + α • x) + α • ((t + 1) • y) := by
              simp [add_assoc]
      _ = x + α • ((t + 1) • y) := by
              simpa [add_assoc] using congrArg (fun z => z + α • ((t + 1) • y)) hxadd
      _ = x + (α * (t + 1)) • y := by
              simp [smul_smul]
      _ = x + t • y := by
              simp [hmul]
  have hri := hCconv.combo_intrinsicInterior_closure_mem_intrinsicInterior hx hx1cl
    (t := 1 - α) (sub_pos.mpr hα1) (sub_le_self 1 hα0)
  have hcoeff : 1 - (1 - α) = α := by linarith
  rw [hcoeff, hcomb] at hri
  exact hri

/-- For a nonempty convex set `C` in finite dimension, a vector is a recession direction
of its closure exactly when every strictly positive point of the ray from an intrinsic
interior point of `C` lies in `C`. -/
theorem recessionCone_closure_iff_ray_in_C {C : Set E} (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    {x : E} (hx : x ∈ intrinsicInterior ℝ C) :
    ∀ y : E,
      (y ∈ Set.rayRecessionCone ℝ (closure C) ↔
        ∀ t : ℝ, 0 < t → x + t • y ∈ C) := by
  intro y
  constructor
  · intro hy t ht
    have hx' : x ∈ intrinsicInterior ℝ (closure C) := by
      rwa [hCconv.intrinsicInterior_closure]
    have hray := ri_ray_mem hCconv.closure hy hx' t ht.le
    rw [hCconv.intrinsicInterior_closure] at hray
    exact intrinsicInterior_subset hray
  · intro hline
    apply halfline_mem_recessionCone (hCne.mono subset_closure) isClosed_closure
      hCconv.closure (x0 := x)
    intro t ht
    rcases eq_or_lt_of_le ht with hzero | hpos
    · simpa [← hzero] using (subset_closure (intrinsicInterior_subset hx) : x ∈ closure C)
    · exact subset_closure (hline t hpos)

end FiniteDimensional

/-- If a nonempty closed convex set contains a nonnegative ray in a nonzero direction,
that direction lies in the recession cone of the set. Rays from relative-interior points
stay in the relative interior, so the direction also lies in its recession cone. -/
theorem recessionCone_of_exists_halfline {n : Nat} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {y : EuclideanSpace ℝ (Fin n)} (_hy : y ≠ 0)
    (hex : ∃ x, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ C) :
    y ∈ Set.rayRecessionCone ℝ C ∧
      (∀ x ∈ euclideanRelativeInterior n C, ∀ t : ℝ, 0 ≤ t →
        x + t • y ∈ euclideanRelativeInterior n C) ∧
      y ∈ Set.rayRecessionCone ℝ (euclideanRelativeInterior n C) := by
  obtain ⟨x0, hx0⟩ := hex
  have hy_mem := halfline_mem_recessionCone hCne hCclosed hCconv hx0
  have hri : ∀ x ∈ euclideanRelativeInterior n C, ∀ t : ℝ, 0 ≤ t →
      x + t • y ∈ euclideanRelativeInterior n C := by
    rw [euclideanRelativeInterior_eq_intrinsicInterior]
    exact fun _ hx => ri_ray_mem hCconv hy_mem hx
  refine ⟨hy_mem, hri, Set.mem_rayRecessionCone_iff.mpr ?_⟩
  intro x hx
  exact hri x hx

/-- For a nonempty convex set `C` in Euclidean space, the relative interior and closure
have the same recession cone. A vector is a recession direction of the closure exactly
when the ray from a given relative-interior point stays in `C` at every positive parameter. -/
theorem recessionCone_ri_eq_cl_and_characterization {n : Nat}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCconv : Convex ℝ C) :
    Set.rayRecessionCone ℝ (euclideanRelativeInterior n C) =
      Set.rayRecessionCone ℝ (closure C) ∧
      (∀ x ∈ euclideanRelativeInterior n C, ∀ y : EuclideanSpace ℝ (Fin n),
        (y ∈ Set.rayRecessionCone ℝ (closure C) ↔
          ∀ t : ℝ, 0 < t → x + t • y ∈ C)) := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior]
  refine ⟨Set.Subset.antisymm ?_ ?_, fun _ hx => ?_⟩
  · intro y hy
    rw [Set.mem_rayRecessionCone_iff] at hy ⊢
    intro x hx t ht
    have hsub : intrinsicInterior ℝ C ⊆ (fun z => z + t • y) ⁻¹' closure C := by
      intro z hz
      exact subset_closure (intrinsicInterior_subset (hy hz t ht))
    have hclosed : IsClosed ((fun z => z + t • y) ⁻¹' closure C) :=
      isClosed_closure.preimage (continuous_id.add continuous_const)
    exact closure_minimal hsub hclosed (hCconv.closure_intrinsicInterior.symm ▸ hx)
  · intro y hy
    rw [Set.mem_rayRecessionCone_iff]
    intro x hx t ht
    rw [← hCconv.intrinsicInterior_closure] at hx ⊢
    exact ri_ray_mem hCconv.closure hy hx t ht
  · exact recessionCone_closure_iff_ray_in_C hCne hCconv hx
