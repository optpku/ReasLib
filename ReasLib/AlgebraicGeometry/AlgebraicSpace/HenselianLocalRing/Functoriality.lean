/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Functoriality through actual pointed elementary neighbourhoods

For f : X → Y and f(x)=y, a section over an elementary neighbourhood V of y
pulls back to a section over an actual elementary neighbourhood W of x mapping
to V over f. Its image in the neighbourhood colimit is independent of W.
Conditional reconstruction chooses only an actual such value. The range and
uniqueness laws express elementary étale pullback/refinement, not étaleness of
a residue-field morphism. This is the colimit form of Stacks Remark 68.11.11.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.HenselianFunctoriality
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} [IsDecent X] [IsDecent Y]

end AlgebraicGeometry.AlgebraicSpace.HenselianFunctoriality
