/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.FullyFaithful
public import stacks_project.Chap88.«88_27_0_1»
import StacksCheckRecall

/-!
# Completion is fully faithful on locally finite-type morphisms isomorphic over U

In the standing locally Noetherian setup, completing along `T` induces a
bijection on slice Hom-sets, so the completion functor is fully faithful.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

universe u

/- Lemma 88.27.2: completion induces a bijection on morphisms over the base
from a locally Noetherian algebraic space to a locally finite-type algebraic
space isomorphic over the open complement. -/

