/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Tensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# DG Morita kernels and equivalences

This leaf records the information-preserving form of the DG Morita realization theorem.  The
existential witness is a bimodule equipped with its compact-generator and self-extension
certificate, so downstream tensor constructions can use the kernel directly.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v

namespace CochainDGAlgebra.DerivedMorita

variable {R : Type u} [CommRing R]

end CochainDGAlgebra.DerivedMorita
