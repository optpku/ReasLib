/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Coherence
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived restriction along a sequential DGA system

The identity and composition coherence of derived restriction specialize canonically to the
transition maps of a sequential inverse system of cochain DGAs.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace CochainDGAlgebra.InverseSystem.Derived

variable {R : Type u} [CommRing R]

end CochainDGAlgebra.InverseSystem.Derived
