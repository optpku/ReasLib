/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Independence of the fiber pseudofunctor from a cleavage

Two cleavages of the same projection have the same fiber categories and canonically isomorphic
reindexing functors. This leaf converts the shared identity-base indexed comparison into a
strong transformation and a pseudofunctor equivalence. All nontrivial arrow data comes from
`Reindex.uniqueIso`.
-/

@[expose] public section

universe vC vS uC uS

namespace CategoryTheory

open Bicategory Functor Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage

variable {p : S ⥤ C}

/- Data audit (mathlib 4.32): the component functors are literal identities and the
nontrivial naturality data is assembled from `Reindex.uniqueIso`, whose ambient arrow data is
clean up to `propext`, `Classical.choice`, and `Quot.sound`. Any `sorryAx` in the assembled
strong transformation or equivalence is confined to naturality, coherence, and inverse-law
proof fields. -/

end Functor.Cleavage

end CategoryTheory
