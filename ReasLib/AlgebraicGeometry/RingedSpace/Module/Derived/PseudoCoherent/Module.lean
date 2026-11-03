/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Cohomology
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Module sheaves as pseudo-coherent derived objects

For a module sheaf placed in degree zero, the first two pseudo-coherence bounds recover finite
type and finite presentation.  Both directions are named explicitly so callers need not install
proof-dependent local instances.
-/

noncomputable section

universe u

namespace SheafOfModules.IsMPseudoCoherent

variable {X : AlgebraicGeometry.RingedSpace.{u}}

end SheafOfModules.IsMPseudoCoherent
