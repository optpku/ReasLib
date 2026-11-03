/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.Lifting
import StacksCheckRecall

open CategoryTheory

universe u

/- Definition 37.6.1: a scheme morphism is formally unramified when lifts through every affine
first-order thickening over the base are unique whenever they exist. -/

/- Formal unramifiedness gives uniqueness of lifts through nilpotent closed immersions. -/
#check @AlgebraicGeometry.FormallyUnramified.hom_ext

/- Conversely, uniqueness of lifts through affine square-zero thickenings implies formal
unramifiedness. -/
#check @AlgebraicGeometry.FormallyUnramified.of_hom_ext
