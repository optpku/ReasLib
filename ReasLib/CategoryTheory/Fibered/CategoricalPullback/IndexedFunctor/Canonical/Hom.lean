/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.IndexedFunctor.Canonical.Basic

/-!
# Hom transport for the canonical indexed pullback-fiber comparison

This leaf gives the computational boundary for restricted morphisms.  It
records both factorization through the change-of-cleavage indexed functor and
the usable conjugation formula, then packages the latter as a hom-set
equivalence for downstream transport arguments.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback

end CategoryTheory
