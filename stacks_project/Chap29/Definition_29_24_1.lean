/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Definition 29.24.1: a scheme morphism is submersive when its underlying topological map is
a quotient map, and it is universally submersive when every base change is submersive. -/

