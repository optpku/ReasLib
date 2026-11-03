/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Functoriality.Coherence.Composition
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Functoriality.Map.Functor
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctor construction for locally induced two-fibre products

The construction is the composite of the canonical cospan map and explicit pseudo-pullback
pseudofunctor, followed by the generic full-subbicategory and locally induced lifts. Only the
two membership bridges are specific to selected two-fibre products; all pseudofunctor coherence
is inherited from reusable owners.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable [isoClosed : Q.IsClosedUnderIsomorphisms]

namespace pseudofunctor

end pseudofunctor

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
