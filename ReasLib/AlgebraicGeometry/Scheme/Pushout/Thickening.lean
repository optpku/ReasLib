/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Colimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.SurjectivePullback
public import ReasLib.RingTheory.Pullback.LocalizationAway

/-!
# Tools for pushouts along thickenings

This module collects affine thickenings, surjective pullback squares, and the criterion
that a scheme square gives pullbacks of section rings on every open. It also reexports
the fpqc-local approach to colimits and the behavior of ring pullbacks under localization
away from an element.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout

end AlgebraicGeometry.Scheme.Pushout
