/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Scalar
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of scalars for ordinary DG base change

This file gives the concrete comparison behind the restriction-of-scalars square for base
change.  Its components are defined on homogeneous pure tensors, before passing to homotopy or
derived categories.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open ComplexShape DifferentialGradedCategory HomologicalComplex
open scoped DifferentialGradedCategory TensorProduct

namespace DifferentialGradedModule.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {A : CochainDGAlgebra.{u, u} R}

end DifferentialGradedModule.BaseChange
