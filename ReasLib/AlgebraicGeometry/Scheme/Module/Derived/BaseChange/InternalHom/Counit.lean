/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Adjunction.InternalHom

/-!
# Adjunction background for base change of derived internal Hom

This module re-exports the internal Hom comparison for base change, the
composition of derived pushforwards, and the interaction of internal Hom
with monoidal adjunctions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived RingedSite.Hom Scheme.Hom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.DerivedBaseChange.InternalHom

variable {X X' S S' : Scheme.{u}}
variable (g' : X' ⟶ X) {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

end AlgebraicGeometry.Scheme.Hom.DerivedBaseChange.InternalHom

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange.InternalHom

end AlgebraicGeometry.Scheme.TorIndependentBaseChange.InternalHom
