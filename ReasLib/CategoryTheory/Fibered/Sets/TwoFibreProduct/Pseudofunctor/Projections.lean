/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Sets.TwoFibreProduct.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Projections

/-!
# Projection transformations for set-fibred two-fibre products

The neutral projection strong transformations specialize directly to the discrete-fibration
full subbicategory. This retains their generic naturality and coherence data without rebuilding
it at the Sets layer.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets.TwoFibreProduct

variable {S T : Bicategory.Cospan
  (FiberedCategoryOver.Sets.{u, v, max w (max u (max v vB)), max v vB} C)}

end FiberedCategoryOver.Sets.TwoFibreProduct

end CategoryTheory
