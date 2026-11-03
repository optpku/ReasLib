/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiniteLocallyFree.Blowup
import StacksCheckRecall

/-!
# Finite locally free morphisms of algebraic spaces after admissible blowups

A proper morphism of algebraic spaces that is finite locally free over a
quasi-compact open of a qcqs base becomes finite locally free after a
`U`-admissible blowup, on the strict transform.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.39.2: Let `S` be a scheme. Let `f : X ⟶ B` be a morphism of
algebraic spaces over `S`. Let `U ⊂ B` be an open subspace. Assume `B` is
quasi-compact and quasi-separated, `U` is quasi-compact, `f : X ⟶ B` is proper,
and `f⁻¹(U) ⟶ U` is finite locally free. Then there exists a `U`-admissible
blowup `B' ⟶ B` such that the strict transform `X'` of `X` is finite locally
free over `B'`. -/

end AlgebraicGeometry.AlgebraicSpace
