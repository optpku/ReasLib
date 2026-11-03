/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 66.22.1 (1): the étale-site stalk `𝒪_{X, xbar}` of the structure sheaf of `X`
identifies with the étale-site stalk `𝒪_{U, ubar}` of a scheme étale neighbourhood
`(U, ubar)` of `xbar`. -/

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {xbar : AlgebraicSpace.GeometricPoint X}
variable (N : AlgebraicSpace.GeometricPoint.SmallEtaleNeighborhood xbar)

/- Lemma 66.22.1 (2): the étale-site stalk `𝒪_{U, ubar}` is a strict henselization of the
Zariski local ring of `U` at the center `u` of `ubar`. -/

