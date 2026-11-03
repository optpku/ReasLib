/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Noetherian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S}  

/- Lemma 103.17.1 (1): on a locally Noetherian algebraic stack `X`, an `𝒪_X`-module
`F` is of finite presentation iff it is quasi-coherent and of finite type. -/

/- Lemma 103.17.1 (2): `F` is of finite presentation iff it is quasi-coherent and
for every morphism `f : U.toGroupoids ⟶ X` from a locally Noetherian algebraic
space, `f^* F |_{U_étale}` is coherent. -/

/- Lemma 103.17.1 (3): `F` is of finite presentation iff it is quasi-coherent and
there exists an algebraic space `U` and a locally of finite type, flat, surjective
morphism `f : U.toGroupoids ⟶ X` such that `f^* F |_{U_étale}` is coherent. -/

end AlgebraicGeometry.AlgebraicStack
