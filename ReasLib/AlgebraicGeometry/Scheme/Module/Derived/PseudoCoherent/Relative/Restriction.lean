/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.AffineSpace.StandardZariskiCover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative pseudo-coherence and affine open covers

This module re-exports the framework for relative pseudo-coherence on
schemes together with the standard Zariski cover and derived restriction
interfaces used for affine-space charts.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
  (E : RingedSpace.ModuleDerived X.toRingedSpace) (m : ℤ)

end AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver
