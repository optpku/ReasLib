/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Compactification
public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps.BaseChange
public import ReasLib.AlgebraicGeometry.BivariantClass.PushforwardComp
public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.BaseChange
public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity.BaseChange

/-!
# Base-change imports for compactified localized Chern classes

This module re-exports the base-change interfaces for envelope Chern
operations, localized extensions, and the infinity divisor in a relative
projective line. It also exports composition of bivariant pushforwards.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
