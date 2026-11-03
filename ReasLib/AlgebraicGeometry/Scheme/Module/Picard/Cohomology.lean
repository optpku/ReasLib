/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf.LocallyRinged
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology.Equiv
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged

/-!
# Picard groups and units cohomology of schemes
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (τ : StandardTopology) (X : Scheme.{u})

variable {X : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.toRingedSpace) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.toRingedSpace) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme
