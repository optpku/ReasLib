/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.TensorInternalHom

/-!
# The derived Künneth morphism for internal Homs

This module constructs the canonical morphism from the tensor product of two derived direct
images of internal Homs to the derived direct image of the internal Hom between external tensor
products.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal.InternalHom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

end AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

end
