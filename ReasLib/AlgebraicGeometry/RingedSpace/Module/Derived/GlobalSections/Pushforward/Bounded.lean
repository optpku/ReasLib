/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow.Single
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below derived global sections of a direct image

The common target for change of space is `D⁺(Γ(Y, 𝒪_Y))`: derived global sections on
`X` are followed by restriction of scalars along `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.  This
retains module linearity and makes the variance in the textbook map explicit.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Bounded

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Bounded
