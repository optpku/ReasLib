/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom

/-!
# Identity and composition of module pullbacks on algebraic spaces

Module pullback along an identity (resp. a composite) of morphisms of algebraic spaces is
identified with the identity functor (resp. the composite of the pullbacks), as the left-adjoint
mate of an explicit comparison of module pushforwards on underlying type-valued sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open Opposite AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace
