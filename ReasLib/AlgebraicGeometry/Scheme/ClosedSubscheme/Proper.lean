/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback
import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Proper closed subsets over a base scheme

This leaf defines properness over a base for a closed subset through its
canonical reduced induced closed subscheme. The definition is a transparent
view of Mathlib's `IsProper` predicate; local finite type is needed only by the
comparison theorem for arbitrary closed-subscheme structures.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ClosedSubset

/-- A closed subset `Z ⊆ X` is proper over `S` when its reduced induced closed subscheme is
proper over `S`. -/
@[stacks 0CYM]
abbrev IsProperOver
    {X S : Scheme.{u}} (f : X ⟶ S) (Z : TopologicalSpace.Closeds X) : Prop :=
  IsProper ((Scheme.ClosedSubschemeStructure.reduced Z).ι ≫ f)

/-- Properness over a base is inherited by closed subsets. -/
theorem IsProperOver.mono
    {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f]
    {Y Z : TopologicalSpace.Closeds X} (hYZ : Y ≤ Z) [hZ : IsProperOver f Z] :
    IsProperOver f Y := by
  change IsProper ((Scheme.IdealSheafData.vanishingIdeal Y).subschemeι ≫ f)
  rw [← Scheme.IdealSheafData.inclusion_subschemeι
    (Scheme.IdealSheafData.vanishingIdeal_antimono hYZ), Category.assoc]
  exact MorphismProperty.comp_mem (@IsProper)
    (Scheme.IdealSheafData.inclusion
      (Scheme.IdealSheafData.vanishingIdeal_antimono hYZ))
    ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ f)
    inferInstance hZ

end ClosedSubset

end AlgebraicGeometry
