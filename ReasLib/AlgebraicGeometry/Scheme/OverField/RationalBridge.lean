/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Component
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
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# Component intersections for rational bridges

For an irreducible component of a scheme over a field, the reduced component, the closure of
its complement and their intersection are constructed in `SchemeOverField.Component`.
This module records the degree condition on the section algebras of a rational bridge.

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
end AlgebraicGeometry
