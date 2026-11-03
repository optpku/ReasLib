/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm
import Mathlib.Tactic.CrossRefAttribute

/-!
# Norms of morphisms of invertible modules

This file owns the norm morphism between Picard representatives and its fiberwise zero-locus
criterion.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (π : X ⟶ Y) (d : ℕ)

end AlgebraicGeometry.Scheme
