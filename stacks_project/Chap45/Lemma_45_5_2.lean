/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.Representability
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

universe u

variable {k : Type u} [Field k]

/- Lemma 45.5.2: the degree-`i` Chow-group functor on rational Chow motives is
 corepresented by the Tate-twisted unit, functorially in the motive. -/

