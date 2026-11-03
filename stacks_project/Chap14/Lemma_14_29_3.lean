/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Homotopy
import StacksCheckRecall

/-!
@stack 01A4
-/

@[expose] public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : SimplicialObject A} {a b : U ⟶ V}

/- Lemma 14.29.3 (01A4): a prescribed chain homotopy between `N(a)` and `N(b)` is induced by
a directed simplicial homotopy from `a` to `b`, with equality of the canonical normalized-Moore
homotopies. -/

/- The reusable canonical formulation is surjectivity of the normalized-Moore homotopy map. -/

end CategoryTheory.SimplicialObject
