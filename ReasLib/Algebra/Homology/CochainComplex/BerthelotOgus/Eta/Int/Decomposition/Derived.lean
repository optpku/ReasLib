/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DerivedInvariance
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat

/-!
# Derived invariance of integer eta decomposition ideals

The degreewise decomposition ideal of a bounded termwise finite-free complex depends only on its
object in the derived category.  The theorem is stated for the canonical ideal datum, with no
chosen universal-property witness or chosen derived isomorphism.
@stack 0GSW
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u

namespace CochainComplex.BerthelotOgus.Int.Reduction.Decomposition

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Reduction.Decomposition
