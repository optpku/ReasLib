/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.NatTrans.Construction
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison

/-!
# Whiskering and section naturality for inertia

This leaf owns the horizontal functoriality of the natural-transformation action, together with
its forgetful and identity-section naturality equations.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD uE vE

namespace CategoryTheory
namespace Inertia

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

end Inertia
end CategoryTheory
