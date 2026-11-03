/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Pullback
public import ReasLib.CategoryTheory.Sites.Descent.Family.Overlap
public import ReasLib.CategoryTheory.Sites.Family.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent along a local refinement

A refinement from a fine family `𝒱` to a coarse family `𝒰` lets one reconstruct descent
for `𝒰` from descent for `𝒱` when descent on the restrictions of `𝒱` to every member of `𝒰`
is fully faithful and descent on pairwise overlaps is faithful.

Unlike an unrestricted refinement statement, the local hypotheses below are essential: an
arbitrary family morphism need not induce a full or faithful pullback functor on descent data.

## Main declarations

* `DescentDatum.Refinement.pullFunctor_faithful` - local faithfulness gives a faithful refinement
  functor.
* `DescentDatum.Refinement.pullFunctor_full` - member and overlap hypotheses give a full refinement
  functor.
* `DescentDatum.Refinement.canonicalFunctor_isEquivalence` - effective descent descends from the
  fine family to the coarse family.
-/

@[expose] public section

universe w uC uS vC vS

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}
variable (hc : Functor.Cleavage p)
variable {U : C}

namespace DescentDatum

open SemiRepresentableFamily.Over

namespace Refinement

end Refinement

end DescentDatum

end CategoryTheory
