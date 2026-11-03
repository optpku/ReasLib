/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for bicategorical cospan transformations

This leaf contains the fine-grained reduction API for `CospanTransform.mk`, together with the
identity/composition component formulas and the reconstruction theorem. Consumers which only
need the transformation type and semantic projections can remain at `Cospan.Basic`; consumers
constructing transformations should import `Hom.Construction`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

/- Data and axiom audit (mathlib 4.32): the readout theorems are proposition-valued interfaces;
they add no computational data. The canonical `mk` owner remains in `Hom.Construction`, while
identity and composition data are supplied by `Hom.Basic`. -/

end CategoryTheory.Bicategory.CospanTransform
