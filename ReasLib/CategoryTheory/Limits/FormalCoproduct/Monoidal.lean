/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Pointwise tensor maps for formal coproduct presheaves

The extension `FormalCoproduct.evalOp` is defined by products.  This leaf records the canonical
map from the tensor of two such products to the product of the corresponding tensor factors.  It
is the coefficient-independent row map used by Cech Alexander--Whitney constructions; it does not
claim a tensor-preservation isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Opposite

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Limits.FormalCoproduct

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [MonoidalCategory A] [HasProducts.{w} A]

/-- 20.25.3.2 (07MB): the indexed tensor map on one formal-coproduct component. -/
@[stacks 07MB "formal-coproduct tensor component"]
noncomputable def evalOpTensorApp (F G : Cᵒᵖ ⥤ A) (X : (FormalCoproduct.{w} C)ᵒᵖ) :
    (((evalOp.{w} C A).obj F) ⊗ ((evalOp.{w} C A).obj G)).obj X ⟶
      ((evalOp.{w} C A).obj (F ⊗ G)).obj X :=
  Pi.lift (fun i ↦
    Pi.π (fun j : X.unop.I ↦ F.obj (op (X.unop.obj j))) i ⊗ₘ
      Pi.π (fun j : X.unop.I ↦ G.obj (op (X.unop.obj j))) i)

end CategoryTheory.Limits.FormalCoproduct

end
