/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex.MapIso.Coherence
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice

/-!
# Identity cartesian functors and change of cleavage

For the identity cartesian based functor, the general reindexing comparison is exactly the
canonical comparison between the two cleavages, with the orientation dictated by `mapIso`.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor

namespace CartesianBasedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S] {p : S ⥤ C}

end CartesianBasedFunctor

end CategoryTheory
