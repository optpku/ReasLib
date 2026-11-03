/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjunction for associated module sheaves

The associated-module functor is left adjoint to module-valued global sections with scalars
restricted along `alpha : R →+* Γ(X, O_X)`. The identity-scalar specialization recovers ordinary
global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

end AlgebraicGeometry.RingedSpace.Module.Associated
