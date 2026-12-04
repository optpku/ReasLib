/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.AlgebraicGeometry.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Power series and pullback imports for total Chern classes

This module re-exports the Chern class theory imports and the formal
power series used to assemble the degreewise classes into a total class.
It also exposes pullback on the Grothendieck ring of vector bundles and
on the Picard group of invertible modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

end AlgebraicGeometry.ChernClass
