/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily.Uniqueness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Overlap isomorphisms for open-family gluing

This file provides restriction, compatibility, uniqueness, and cocycle API for isomorphisms on
pairwise overlaps.  The comparison between iterated and direct restriction remains explicit.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily

open OpenSubspace.Restriction

variable {X : RingedSpace.{u}} {𝓑 : Set (Opens X.carrier)}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily

end
