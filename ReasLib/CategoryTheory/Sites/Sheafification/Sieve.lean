/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# Sheafification of sieve inclusions

This leaf connects a covering sieve with the weak-equivalence condition on
its canonical inclusion into a representable presheaf.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.Sieve

variable {C : Type u} [Category.{v} C] {U : C}

end CategoryTheory.Sieve
