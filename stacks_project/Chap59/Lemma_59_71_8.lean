/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.EssentiallyConstant
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/- Lemma 59.71.8 (1): on a quasi-compact quasi-separated scheme, a filtered colimit of
constructible étale sheaves of sets that is itself constructible has essentially constant
ind-object, with value the colimit sheaf. -/

/- Lemma 59.71.8 (2): on a quasi-compact quasi-separated scheme, a filtered colimit of
constructible étale abelian sheaves that is itself constructible has essentially constant
ind-object, with value the colimit sheaf. -/

/- Lemma 59.71.8 (3): on a quasi-compact quasi-separated scheme, for a Noetherian ring `Λ`,
a filtered colimit of constructible étale sheaves of `Λ`-modules that is itself constructible
has essentially constant ind-object, with value the colimit sheaf. -/

end CategoryTheory.Sheaf
