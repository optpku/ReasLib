/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.FormalGlueing
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

/- Lemma 81.10.5: For a morphism which is an isomorphism over a closed subspace
and flat along its inverse image, the canonical derived pullback-pushforward
counit is invertible on quasi-coherent complexes supported on that inverse image. -/

