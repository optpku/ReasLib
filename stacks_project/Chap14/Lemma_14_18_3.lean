/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.Splitting
import StacksCheckRecall

/-!
@stack 017S
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

noncomputable section

namespace SSet

variable {U V : SSet.{u}} (f : U ⟶ V)
variable (hPreserves : SSet.preservesNondegenerate f)

/- Lemma 14.18.3 (1): injectivity on nondegenerate simplices implies degreewise injectivity. -/

/- Lemma 14.18.3 (2): surjectivity on nondegenerate simplices implies degreewise
surjectivity. -/

/- Lemma 14.18.3 (3): bijectivity on nondegenerate simplices implies degreewise bijectivity. -/

end SSet
