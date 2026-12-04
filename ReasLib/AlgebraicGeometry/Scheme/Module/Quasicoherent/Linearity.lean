/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

/-!
# Linearity imports for quasi-coherent modules

This module brings together linear functors, the action of global functions
on module sheaves on a ringed space, and the category of quasi-coherent
modules on a scheme. A morphism `X ⟶ Spec R` supplies the ring map from
`R` to the global functions on `X`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace toRingedSpace

end toRingedSpace

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y Z : Scheme.{u}}

namespace LinearOver

end LinearOver

end AlgebraicGeometry.Scheme.QCoh
