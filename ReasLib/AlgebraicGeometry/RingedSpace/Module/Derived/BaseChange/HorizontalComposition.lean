/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.CategoryTheory.Adjunction.BaseChange.HorizontalComposition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Horizontal composition of unbounded ringed-space base-change maps

The generic adjunction-mate pasting API specializes directly to derived module pullback and
pushforward.  Composite pullback identifications remain explicit data, so callers may use either
canonical comparison isomorphisms or application-specific ones.
-/

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange.HorizontalComposition

variable {X₂ X₁ X₀ Y₂ Y₁ Y₀ : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange.HorizontalComposition
