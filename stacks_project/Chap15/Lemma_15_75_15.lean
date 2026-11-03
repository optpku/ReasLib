/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Duality
import StacksCheckRecall

/-!
# Lemma 15.75.15 (07VI)

For a perfect object of `D(A)`, the canonical dual `RHom_A(K, A[0])` is perfect, the
bidual map is an isomorphism, and tensoring with the dual computes `RHom_A(K, -)` and
its degree-zero `Ext` comparison.  The reusable module-facing objects and comparison maps
are owned by `CategoryTheory.DerivedCategory.Perfect.Duality`; this file is the
source-facing recall surface.

@stack 07VI
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.DerivedCategory.Perfect

namespace CategoryTheory.DerivedCategory.Perfect.Duality

end CategoryTheory.DerivedCategory.Perfect.Duality

end
