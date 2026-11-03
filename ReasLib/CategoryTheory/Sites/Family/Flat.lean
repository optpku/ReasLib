/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Sites.Flat
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Covering families supplied by representable flatness

This leaf separates the functor-theoretic nonemptiness of structured-arrow
categories from its site-theoretic singleton-cover consequence.
-/

@[expose] public section

universe uC uD vC vD

namespace CategoryTheory

open SemiRepresentableFamily.Over

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace RepresentablyFlat

end RepresentablyFlat

end CategoryTheory
