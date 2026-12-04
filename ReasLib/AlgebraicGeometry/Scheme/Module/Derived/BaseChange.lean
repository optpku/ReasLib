/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence

/-!
# Derived base change for scheme modules

This module re-exports the unbounded derived base-change comparison for
commutative squares of ringed spaces, together with the closed-immersion API
and the stalkwise notion of Tor independence for schemes over a common base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.DerivedBaseChange

variable {X X' S S' : Scheme.{u}}
variable {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

end AlgebraicGeometry.Scheme.Hom.DerivedBaseChange

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange

variable {Z' Z X' X : Scheme.{u}}

end AlgebraicGeometry.Scheme.TorIndependentBaseChange
