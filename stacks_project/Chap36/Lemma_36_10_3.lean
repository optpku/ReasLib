/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Noetherian
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
public import stacks_project.Chap36.Lemma_36_10_1_PseudoCoherent

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

/- Lemma 36.10.3 (1): over a Noetherian scheme, an object of `D_QCoh(𝒪_X)` is
`m`-pseudo-coherent exactly when it is bounded above and its cohomology sheaves in degrees
`i ≥ m` are coherent. -/

/- Lemma 36.10.3 (2): over a Noetherian scheme, an object of `D_QCoh(𝒪_X)` is
pseudo-coherent exactly when it is bounded above and has coherent cohomology in every degree. -/

