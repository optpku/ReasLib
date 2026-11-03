/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Étale neighbourhoods of a point of an algebraic space

An étale neighbourhood of a point `x` of an algebraic space `X` is an étale morphism from a
scheme into `X` together with a selected point lying over `x`. It is elementary when the
induced residue-field morphism `Spec(κ(u)) ⟶ X` is a monomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end EtaleNeighborhood

namespace EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}

namespace Elementary

namespace Hom

end Hom

end Elementary

namespace Hom

end Hom

end EtaleNeighborhood

end AlgebraicGeometry.AlgebraicSpace
