/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.HomOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Interleavings of global left derived module systems

An interleaving uses a common strictly increasing reindexing and alternating cross-index
morphisms between two objects of the global left derived category.  Consecutive alternating
morphisms recover the canonical transition of the corresponding object.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived.Left

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.Derived.Left
