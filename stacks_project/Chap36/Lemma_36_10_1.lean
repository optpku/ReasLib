/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import stacks_project.Chap36.Lemma_36_10_1_PseudoCoherent
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 36.10.1 (1): above the cutoff, the cohomology sheaves of an
`m`-pseudo-coherent derived `𝒪_X`-module on a scheme are quasi-coherent. -/

/- Lemma 36.10.1 (2): the degree-`m` cohomology sheaf of an `m`-pseudo-coherent
derived `𝒪_X`-module on a scheme is a quotient of a quasi-coherent module. -/

/- Lemma 36.10.1 (3): a pseudo-coherent derived `𝒪_X`-module on a scheme has
quasi-coherent cohomology in every degree. -/

