/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.SeparableDegree
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.FieldTheory.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# Component intersections for rational bridges

For an irreducible component of a scheme over a field, this module constructs the
component with its reduced closed subscheme structure and the scheme-theoretic
closure of its open complement. It forms their scheme-theoretic intersection
from the sum of their ideal sheaves and gives the two canonical inclusions.

The predicate `SectionDegreeTwo` expresses that the target's global sections
form a field and that the induced algebra on the source's global sections has
rank two over that field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace RationalBridge

/-- The reduced component subscheme associated to an irreducible component. -/
noncomputable abbrev componentScheme
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (X.left.irreducibleComponentSubschemeι Z ≫ X.hom)

/-- The open complement of the chosen reduced component. -/
noncomputable def complement
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.Opens :=
  closedImmersionComplement (X.left.irreducibleComponentSubschemeι Z)

/-- The scheme-theoretic closure of the complement of the chosen component. -/
noncomputable abbrev complementScheme
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (schemeTheoreticClosureι (complement X Z) ≫ X.hom)

/-- The vanishing ideal sheaf of the chosen reduced component. -/
noncomputable def componentIdeal
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X.left.irreducibleComponentClosed Z)

/-- The ideal sheaf defining the scheme-theoretic closure of the component complement. -/
noncomputable def complementIdeal
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  schemeTheoreticClosureIdeal (complement X Z)

/-- The scheme-theoretic intersection of the component with its complementary closure. -/
noncomputable abbrev intersectionScheme
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk
    (Scheme.IdealSheafData.inclusion
      (le_sup_left : componentIdeal X Z ≤ componentIdeal X Z ⊔ complementIdeal X Z) ≫
      X.left.irreducibleComponentSubschemeι Z ≫ X.hom)

/-- The canonical inclusion of the intersection into the component. -/
noncomputable def intersectionToComponent
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    (intersectionScheme X Z).left ⟶ (componentScheme X Z).left :=
  Scheme.IdealSheafData.inclusion
    (le_sup_left : componentIdeal X Z ≤ componentIdeal X Z ⊔ complementIdeal X Z)

/-- The canonical inclusion of the intersection into the complementary closure. -/
noncomputable def intersectionToComplement
    {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    (intersectionScheme X Z).left ⟶ (complementScheme X Z).left :=
  Scheme.IdealSheafData.inclusion
    (le_sup_right : complementIdeal X Z ≤ componentIdeal X Z ⊔ complementIdeal X Z)

/-- The explicit algebra on global sections induced by a scheme morphism. -/
noncomputable abbrev sectionAlgebra
    {k : Type u} [Field k] (C D : SchemeOverField k) (i : D.left ⟶ C.left) :
    Algebra (Scheme.globalSectionsRing C.left) (Scheme.globalSectionsRing D.left) :=
  Scheme.Hom.globalSectionsAlgebra (i ≫ C.left.toSpecΓ)

/-- The rank of global sections over component sections with the morphism-induced scalar action. -/
noncomputable def sectionRank
    {k : Type u} [Field k] (C D : SchemeOverField k) (i : D.left ⟶ C.left) : ℕ :=
  @Module.finrank (Scheme.globalSectionsRing C.left) (Scheme.globalSectionsRing D.left)
    _ _ (sectionAlgebra C D i).toModule

/-- Global sections of the target form a field and the source section algebra has degree two. -/
structure SectionDegreeTwo
    {k : Type u} [Field k] (C D : SchemeOverField k) (i : D.left ⟶ C.left) : Prop where
  /-- The target global-section ring is a field. -/
  base_isField : IsField (Scheme.globalSectionsRing C.left)
  /-- The source section algebra has rank two. -/
  degree : sectionRank C D i = 2

/-- Construct a degree-two section predicate from fieldness and the section rank. -/
def SectionDegreeTwo.ofMap
    {k : Type u} [Field k] (C D : SchemeOverField k) (i : D.left ⟶ C.left)
    (base_isField : IsField (Scheme.globalSectionsRing C.left))
    (degree : sectionRank C D i = 2) : SectionDegreeTwo C D i :=
  { base_isField := base_isField, degree := degree }

end RationalBridge

namespace RationalBridge

variable {k : Type u} [Field k] (X : SchemeOverField k) [h_proper : IsProper X.hom]
  (h_dimension : topologicalKrullDim X.left = 1)
  (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))

end RationalBridge
end AlgebraicGeometry
