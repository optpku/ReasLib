/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.LargestSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasicoherent modules along closed immersions

This file owns the exceptional inverse image on quasicoherent modules along a closed immersion
and its adjunction with pushforward.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.QCoh
