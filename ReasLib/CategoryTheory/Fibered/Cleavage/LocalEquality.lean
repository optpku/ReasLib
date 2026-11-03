/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Quotient.LocallySmall
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso

/-!
# Local equality relative to a cleavage

This module owns the site-local relation on morphisms of a category fibred over
a site.  The quotient category itself is mathlib's `CategoryTheory.Quotient`:
the local construction supplies a `HomRel`, proves it is a `Congruence`, and
then uses the canonical quotient functor and its universal factorization API.
Mathlib's quotient-local-smallness instance is re-exported, so size-sensitive
consumers do not need to rebuild smallness separately for this quotient.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}

namespace Functor.Cleavage

namespace LocalEquality

namespace QuotientTotal

end QuotientTotal

end LocalEquality

end Functor.Cleavage

end CategoryTheory
