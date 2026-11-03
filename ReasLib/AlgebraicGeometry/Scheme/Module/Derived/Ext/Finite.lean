/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finiteness of derived Ext over an affine base

Derived extensions from a bounded-above coherent complex to a bounded-below coherent complex on a
proper scheme form finite modules over the Noetherian affine base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.Scheme.Hom.DerivedExt

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.DerivedExt
