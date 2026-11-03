/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap77.Lemma_77_11_2
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 
variable [LocallyOfFiniteType f]   (n : ℕ)

/- Definition 77.11.3: `ℱ` is flat over `Y` in dimensions at least `n` when the
equivalent conditions of Lemma 77.11.2 hold. -/

