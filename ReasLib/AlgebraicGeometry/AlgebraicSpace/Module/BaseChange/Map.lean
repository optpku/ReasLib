/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Base change of a module morphism on an algebraic space

Pulling a morphism of quasi-coherent modules on an algebraic space `X` back along the
projection `X ×_B T ⟶ X` associated to a test scheme `T` over `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

/-- The fibre product `X ×_B T` of an algebraic space `X` with a scheme `T` over `B`. -/
abbrev baseChangeSpace {T : Over S} (a : ofOver T ⟶ B) : AlgebraicSpace S :=
  Limits.pullback f a

/-- The projection `X ×_B T ⟶ X`. -/
abbrev baseChangeProj {T : Over S} (a : ofOver T ⟶ B) : baseChangeSpace f a ⟶ X :=
  Limits.pullback.fst f a

end AlgebraicGeometry.AlgebraicSpace.Modules
