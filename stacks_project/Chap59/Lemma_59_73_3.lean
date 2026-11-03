/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X Y : Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]

/- Lemma 59.73.3 (1): surjective pullback detects constructibility of étale sheaves of sets
over quasi-compact and quasi-separated schemes. -/

/- Lemma 59.73.3 (2): surjective pullback detects constructibility of étale abelian sheaves
over quasi-compact and quasi-separated schemes. -/

/- Lemma 59.73.3 (3): surjective pullback detects constructibility of étale sheaves of
modules over a Noetherian ring on quasi-compact and quasi-separated schemes. -/

end CategoryTheory.Sheaf
