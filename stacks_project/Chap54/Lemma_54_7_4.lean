/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.ConormalDegree

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 54.7.4: in Situation 54.7.1, if `X` is normal and a nonempty effective
Cartier divisor `D` is set-theoretically contained in the special fibre, then some
irreducible component `C i` is contained in `D` and the restriction of the conormal
sheaf, represented by the pullback of the ideal sheaf `D.negSheaf`, has positive degree. -/

