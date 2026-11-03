/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Surjectivity
import StacksCheckRecall

/-!
# Lemma 77.9.3

In Situation 77.7.1, if `f` is locally of finite presentation, `𝒢` is of finite
type, and the support of `𝒢` is proper over `B`, then `F_surj` is the algebraic
space `surjectivityOpenSubspace f u`, and `F_surj ⟶ B` is an open immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 77.9.3. Surjectivity after base change is represented by the open subspace
complementary to the image of the cokernel support. -/

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable  [LocallyOfFinitePresentation f]

