/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pullback of pseudo-coherent derived modules on ringed spaces

This leaf specializes the bundled ringed-site theorem to the canonical site of opens.  Its public
surface contains no cover, localization, or derived-category implementation parameters.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent
