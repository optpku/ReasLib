/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import stacks_project.Chap65.Lemma_65_12_4_Immersion
public import stacks_project.Chap76.Lemma_76_44_1_EtaleLocalOnTarget

/-!
# Regular immersions of algebraic spaces

This module retains the source-facing compatibility instances for the
immersion interface of regular immersions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
