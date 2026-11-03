/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Tensor
import StacksCheckRecall

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Remark 22.37.3 (09SS): the zero-detection hypothesis may be replaced by classical generation
of the compact subcategory. -/

/- If the derived Hom from the bimodule to the regular object is compact, weak generation of the
compact subcategory suffices. -/

#check @CategoryTheory.IsClassicalGeneratorOfCompacts
#check @CategoryTheory.IsWeakGeneratorOfCompacts

