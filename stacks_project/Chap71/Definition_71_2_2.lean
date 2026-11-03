/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedPoints.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AssociatedPoints
import StacksCheckRecall

/-!
# Definition 71.2.2

Weakly associated points of quasi-coherent modules on algebraic spaces, the
locus `WeakAss(F)`, the space-level locus `WeakAss(X) = WeakAss(𝒪_X)`, and the
locally Noetherian identification `Ass = WeakAss`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Definition 71.2.2 (1): a point `x ∈ |X|` is weakly associated to a
quasi-coherent `𝒪_X`-module `F` when the equivalent étale-chart and étale-stalk
conditions of Lemma 71.2.1 hold. -/

/- Definition 71.2.2 (2): `WeakAss(F)` is the set of weakly associated points of
`F`. -/

/- Definition 71.2.2 (3): the weakly associated points of `X` are the weakly
associated points of `𝒪_X`. -/

/- Definition 71.2.2 (4): if `X` is locally Noetherian, then `x` is associated to
`F` if and only if it is weakly associated, and `Ass(F) = WeakAss(F)`. -/

/- Definition 71.2.2 (5): if `X` is locally Noetherian, then `x` is an associated
point of `X` if and only if it is a weakly associated point of `X`. -/

