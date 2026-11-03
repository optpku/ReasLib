/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.SelfExt
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morita Kernels for Differential Graded Modules

This leaf owns the compact-generator and self-extension predicate used to recognize a DG
bimodule as a Morita kernel.  The realization theorem for transporting kernels along an arbitrary
equivalence lives in the sibling `DerivedMorita` leaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v uD vD

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

end DifferentialGradedBimodule
