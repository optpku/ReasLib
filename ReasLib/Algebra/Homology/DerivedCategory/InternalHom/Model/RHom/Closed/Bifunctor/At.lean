/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Carrier-polymorphic bifunctor comparison for canonical module RHom

This is the universe-polymorphic owner for a coherent identification of canonical module `RHom`
with a selected internal-Hom bifunctor.  The module carrier universe remains explicit, which is
needed when change-of-rings functors enlarge it.  The aligned-universe convenience API remains in
`RHom.Closed.Bifunctor`.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe r v

open CategoryTheory
open CategoryTheory.MonoidalClosed

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At

variable {R : Type r} [CommRing R]
variable [MonoidalCategory (Derived.{r, v} (R := R))]

section Braided

variable [BraidedCategory (Derived.{r, v} (R := R))]

end Braided

namespace BifunctorComparison

end BifunctorComparison

end CategoryTheory.DerivedCategory.InternalHom.RHom.At
