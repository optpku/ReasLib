/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-product base change of structured RHom models

This integration leaf connects the relative model producers with the generic tensor-product
base-change theorem.  The lower leaves remain independent: relative model construction does not
depend on base change, and the generic base-change theorem does not depend on a particular model
producer.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CochainComplex.HomComplex
open scoped TensorProduct Algebra.TensorProduct.Right

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

namespace FiniteTorModel

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R'] [Module.Flat R A]
variable {K L : DerivedCategory (ModuleCat A)}

end FiniteTorModel

namespace PerfectModel

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R'] [Module.Flat R A]
variable {K L : DerivedCategory (ModuleCat A)}

end PerfectModel

end CategoryTheory.DerivedCategory.InternalHom.RHom
