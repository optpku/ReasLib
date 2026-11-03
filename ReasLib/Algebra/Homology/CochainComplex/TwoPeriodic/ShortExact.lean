/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Short Exact Sequences of Two-Periodic Complexes

This file records finite-length and multiplicity consequences of a short exact sequence of
two-periodic cochain complexes of modules.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R]
variable {S : ShortComplex (CochainComplex (ModuleCat.{v} R) (ZMod 2))}

end CategoryTheory.ShortComplex.ShortExact
