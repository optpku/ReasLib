/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Projective scheme morphisms

This file defines presentations of projective, H-projective, and locally projective scheme
morphisms using projective-bundle and relative-projective-space data.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A presentation of `f` as a closed immersion into a chosen projective bundle over its target. -/
structure ProjectivePresentation
    {P : Scheme.{u}} (f : X ⟶ S) (π : P ⟶ S) (i : X ⟶ P) : Prop where
  /-- The comparison morphism is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The comparison morphism lies over `f`. -/
  comp_eq : i ≫ π = f

namespace ProjectivePresentation

variable {P : Scheme.{u}} {π : P ⟶ S} {i : X ⟶ P}

/-- A closed immersion over the base morphism determines a projective presentation. -/
def ofClosedImmersion
    (h_i : IsClosedImmersion i) (h_comp : i ≫ π = f) :
    ProjectivePresentation f π i :=
  ⟨h_i, h_comp⟩

end ProjectivePresentation

end

end AlgebraicGeometry
