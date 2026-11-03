/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of scalars along a sequential DGA system

This leaf records the identity and composition comparisons for restricting a differential
graded module along transition maps of a sequential inverse system of DGAs.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace CochainDGAlgebra.InverseSystem

variable {R : Type u} [CommRing R]

namespace restrictModuleReflIso

end restrictModuleReflIso

namespace restrictModuleCompIso

end restrictModuleCompIso

end CochainDGAlgebra.InverseSystem
