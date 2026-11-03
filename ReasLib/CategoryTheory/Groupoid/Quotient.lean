/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.CategoryTheory.Cofibered.Grothendieck

/-!
# Quotient of a groupoid in functors

The quotient of a groupoid in functors is the Grothendieck realization of its
evaluation functor. Its canonical quotient morphism sends an element to the
corresponding pair and a base arrow to a transported identity morphism.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GroupoidInFunctors
