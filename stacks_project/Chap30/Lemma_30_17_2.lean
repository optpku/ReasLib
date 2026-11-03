/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Finite
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 30.17.2: let `R` be a Noetherian ring, let `f : Y ⟶ X` be a finite surjective
morphism of schemes proper over `R`, and let `L` be an invertible `𝒪_X`-module. Then
`L` is ample if and only if `f^* L` is ample. -/

