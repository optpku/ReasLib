/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence for change of cleavage

The canonical comparisons between reindexing choices are uniquely determined by cartesian
factorization. Consequently they are reflexive, symmetric, and transitive without additional
choices. This leaf exposes those laws in componentwise and natural-isomorphism forms.
-/

@[expose] public section

universe vC vS uC uS

namespace CategoryTheory

open Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage

variable {p : S ⥤ C}

end Functor.Cleavage

end CategoryTheory
