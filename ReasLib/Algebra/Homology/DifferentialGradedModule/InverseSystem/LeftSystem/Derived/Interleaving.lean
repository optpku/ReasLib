/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Interleaving
import Mathlib.Tactic.CrossRefAttribute

/-!
# Interleavings of ordinary left DG-module systems in derived stage categories

Two ordinary left DG-module systems are interleaved when their derived stages admit alternating
cross-index morphisms along a common strictly increasing reindexing, and consecutive maps recover
the canonical derived transitions.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite
open DifferentialGradedModule.InverseSystem.Derived.Left

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived

variable {R : Type u} [CommRing R]

namespace Interleaving

end Interleaving

namespace AreProIsomorphic

end AreProIsomorphic

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived
