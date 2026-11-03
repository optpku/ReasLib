/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.AffineProjSym
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.SmallProjectiveFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import Mathlib.AlgebraicGeometry.Limits

/-! Explicit Proj(Sym) chart atlas and quotient-functor carrier for P(E). -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
variable {S : Scheme.{u}} {X : AlgebraicSpace S}  
open SmallProjectiveFunctor
open AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
