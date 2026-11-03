/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Tensor-ring actions on derived base-change cohomology -/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedBaseChange

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

variable {A' : Type u} [CommRing A']

end CategoryTheory.ModuleCat.DerivedBaseChange

end
