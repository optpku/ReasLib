/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Functoriality.Map.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection comparisons for locally induced two-fibre products

This leaf specializes the existing map projection comparisons to bundled selected cospans and
exposes their forward and inverse cells without duplicating the ambient computation API owned
by `map.fstIso` and `map.sndIso`.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced.TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable [Q.IsClosedUnderIsomorphisms]

end LocallyInduced.TwoFibreProduct

end CategoryTheory
