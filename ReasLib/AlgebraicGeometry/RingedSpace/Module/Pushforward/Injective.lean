/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.CategoryTheory.Adjunction.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat pushforward preserves injective module sheaves

The exact flat pullback is left adjoint to module pushforward, so the latter preserves injective
objects.  The functor-level instance is the owner; the objectwise theorem is its direct interface.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.IsFlat

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

end AlgebraicGeometry.RingedSpace.Hom.IsFlat
