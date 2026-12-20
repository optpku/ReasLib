/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian

/-!
# Restriction of limit-preserving sheaves to locally Noetherian schemes

The full subcategories of set-valued sheaves preserving directed affine limits
and their restriction functor for the five standard topologies.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.Scheme.Over

universe u

namespace AlgebraicGeometry.StandardTopology

/-- A set-valued presheaf over `S` is a sheaf for the standard topology and
preserves directed limits of affine schemes over `S`. -/
def isLimitPreservingSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    ObjectProperty ((Over S)ᵒᵖ ⥤ Type (u + 1)) :=
  fun F ↦ Presheaf.IsSheaf (τ.overTopology S) F ∧
    PreservesDirectedAffineLimits S F

/-- A limit-preserving sheaf satisfies the sheaf condition and directed
affine-limit preservation. -/
theorem isLimitPreservingSheaf_iff (τ : StandardTopology) (S : Scheme.{u})
    (F : (Over S)ᵒᵖ ⥤ Type (u + 1)) :
    isLimitPreservingSheaf τ S F ↔
      Presheaf.IsSheaf (τ.overTopology S) F ∧
        PreservesDirectedAffineLimits S F := Iff.rfl

/-- A limit-preserving sheaf over `S` is a sheaf for `τ.overTopology S`. -/
theorem isSheaf_of_isLimitPreservingSheaf {τ : StandardTopology} {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} (h : isLimitPreservingSheaf τ S F) :
    Presheaf.IsSheaf (τ.overTopology S) F := h.1

/-- A limit-preserving sheaf over `S` preserves directed affine limits. -/
theorem preservesDirectedAffineLimits_of_isLimitPreservingSheaf
    {τ : StandardTopology} {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (h : isLimitPreservingSheaf τ S F) :
    PreservesDirectedAffineLimits S F := h.2

/-- A set-valued presheaf on locally Noetherian schemes over `S` is a sheaf
and preserves directed affine limits in that subcategory. -/
def isLimitPreservingSheafOnNoetherian (τ : StandardTopology) (S : Scheme.{u}) :
    ObjectProperty ((locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)) :=
  fun F ↦ Presheaf.IsSheaf (locallyNoetherianTopology τ S) F ∧
    Extension.PreservesDirectedAffineLimits (locallyNoetherian S) F

/-- A limit-preserving sheaf on locally Noetherian schemes satisfies the sheaf
condition and directed affine-limit preservation on the restricted site. -/
theorem isLimitPreservingSheafOnNoetherian_iff (τ : StandardTopology)
    (S : Scheme.{u}) (F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)) :
    isLimitPreservingSheafOnNoetherian τ S F ↔
      Presheaf.IsSheaf (locallyNoetherianTopology τ S) F ∧
        Extension.PreservesDirectedAffineLimits (locallyNoetherian S) F := Iff.rfl

/-- A limit-preserving sheaf on locally Noetherian schemes is a sheaf for
`locallyNoetherianTopology τ S`. -/
theorem isSheaf_of_isLimitPreservingSheafOnNoetherian {τ : StandardTopology}
    {S : Scheme.{u}} {F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)}
    (h : isLimitPreservingSheafOnNoetherian τ S F) :
    Presheaf.IsSheaf (locallyNoetherianTopology τ S) F := h.1

/-- A limit-preserving sheaf on locally Noetherian schemes preserves directed
affine limits internal to that subcategory. -/
theorem preservesDirectedAffineLimits_of_isLimitPreservingSheafOnNoetherian
    {τ : StandardTopology} {S : Scheme.{u}}
    {F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type (u + 1)}
    (h : isLimitPreservingSheafOnNoetherian τ S F) :
    Extension.PreservesDirectedAffineLimits (locallyNoetherian S) F := h.2

/-- The category of limit-preserving sheaves on the standard site over `S`. -/
abbrev LimitPreservingSheaf (τ : StandardTopology) (S : Scheme.{u}) :=
  (isLimitPreservingSheaf τ S).FullSubcategory

/-- The category of limit-preserving sheaves on the standard site of locally
Noetherian schemes over `S`. -/
abbrev LimitPreservingSheafOnNoetherian (τ : StandardTopology) (S : Scheme.{u}) :=
  (isLimitPreservingSheafOnNoetherian τ S).FullSubcategory

end AlgebraicGeometry.StandardTopology
