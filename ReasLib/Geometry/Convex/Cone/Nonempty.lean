/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Convex.Cone.Basic

/-! # Nonempty cone carriers -/

@[expose] public section

namespace Set

variable {𝕜 E : Type*}

/-- A nonempty cone is a set with a point that is closed under multiplication
by strictly positive scalars. -/
def IsNonemptyCone (𝕜 : Type*) [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] (C : Set E) : Prop :=
  Set.Nonempty C ∧ ∀ ⦃a : 𝕜⦄, 0 < a → ∀ ⦃x : E⦄, x ∈ C → a • x ∈ C

/-- A set is a nonempty cone exactly when it is nonempty and closed under
strictly positive scalar multiplication. -/
theorem isNonemptyCone_iff [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {C : Set E} :
    IsNonemptyCone 𝕜 C ↔
      Set.Nonempty C ∧
        (∀ ⦃a : 𝕜⦄, 0 < a → ∀ ⦃x : E⦄, x ∈ C → a • x ∈ C) :=
  Iff.rfl

section Bundled

variable [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
variable (𝕜)

/-- A set is a nonempty convex cone if it is nonempty and equals the carrier
of its convex cone hull. -/
def IsNonemptyConvexCone (C : Set E) : Prop :=
  Set.Nonempty C ∧ (ConvexCone.hull 𝕜 C : Set E) = C

variable {𝕜}

/-- A set is a nonempty convex cone exactly when it is nonempty and equals the carrier
of its convex cone hull. -/
theorem isNonemptyConvexCone_iff_nonempty_hull_eq {C : Set E} :
    IsNonemptyConvexCone 𝕜 C ↔ Set.Nonempty C ∧ (ConvexCone.hull 𝕜 C : Set E) = C :=
  Iff.rfl

/-- A set is a nonempty convex cone exactly when it is nonempty and closed under
strictly positive scalar multiplication and addition. -/
theorem isNonemptyConvexCone_iff {C : Set E} :
    IsNonemptyConvexCone 𝕜 C ↔
      IsNonemptyCone 𝕜 C ∧
        (∀ ⦃x y : E⦄, x ∈ C → y ∈ C → x + y ∈ C) := by
  constructor
  · rintro ⟨hC_nonempty, hC_hull⟩
    refine ⟨⟨hC_nonempty, ?_⟩, ?_⟩
    · intro a ha x hx
      have hax_hull : a • x ∈ ConvexCone.hull 𝕜 C :=
        (ConvexCone.hull 𝕜 C).smul_mem ha <| ConvexCone.subset_hull hx
      exact hC_hull ▸ hax_hull
    · intro x y hx hy
      have hxy_hull : x + y ∈ ConvexCone.hull 𝕜 C :=
        (ConvexCone.hull 𝕜 C).add_mem (ConvexCone.subset_hull hx) (ConvexCone.subset_hull hy)
      exact hC_hull ▸ hxy_hull
  · rintro ⟨hCone, hadd⟩
    refine ⟨hCone.1, ?_⟩
    refine Set.Subset.antisymm ?_ ConvexCone.subset_hull
    intro x hx
    let K : ConvexCone 𝕜 E :=
      { carrier := C
        smul_mem' := fun {_} ha {_} hx ↦ hCone.2 ha hx
        add_mem' := fun _ hx _ hy ↦ hadd hx hy }
    exact show x ∈ K from ConvexCone.hull_min subset_rfl hx

/-- Bundle a nonempty convex cone with the original set as its carrier. -/
abbrev IsNonemptyConvexCone.toConvexCone {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C) : ConvexCone 𝕜 E :=
  (ConvexCone.hull 𝕜 C).copy C hC.2.symm

/-- The nonempty carrier of a bundled convex cone is a nonempty convex cone. -/
theorem _root_.ConvexCone.toIsNonemptyConvexCone {C : ConvexCone 𝕜 E}
    (hC_nonempty : Set.Nonempty (C : Set E)) :
    IsNonemptyConvexCone 𝕜 (C : Set E) := by
  refine ⟨hC_nonempty, Set.Subset.antisymm ?_ ConvexCone.subset_hull⟩
  intro x hx
  exact ConvexCone.hull_min subset_rfl hx

/-- The convex cone hull of a nonempty convex cone has the original set as its carrier. -/
theorem IsNonemptyConvexCone.hull_eq {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C) :
    (ConvexCone.hull 𝕜 C : Set E) = C :=
  hC.2

/-- A point belongs to the hull of a nonempty convex cone exactly when it belongs
to the cone itself. -/
@[simp] theorem IsNonemptyConvexCone.mem_hull_iff {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C) {x : E} :
    x ∈ ConvexCone.hull 𝕜 C ↔ x ∈ C := by
  simpa using congrArg (fun s : Set E ↦ x ∈ s) hC.hull_eq

/-- A nonempty convex cone is closed under strictly positive scalar multiplication
and is nonempty. -/
theorem IsNonemptyConvexCone.isNonemptyCone {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C) : IsNonemptyCone 𝕜 C :=
  (isNonemptyConvexCone_iff.1 hC).1

/-- The sum of two points in a nonempty convex cone lies in that cone. -/
theorem IsNonemptyConvexCone.add_mem {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C :=
  (isNonemptyConvexCone_iff.1 hC).2 hx hy

end Bundled

/-- A nonempty convex cone in a module is convex. -/
theorem IsNonemptyConvexCone.convex [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {C : Set E} (hC : IsNonemptyConvexCone 𝕜 C) : Convex 𝕜 C :=
  hC.toConvexCone.convex

end Set
