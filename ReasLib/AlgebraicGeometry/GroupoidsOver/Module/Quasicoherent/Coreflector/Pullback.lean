/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback.EtaleRestriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Pullback

/-! # Flat pullback and the quasi-coherent coreflector -/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
