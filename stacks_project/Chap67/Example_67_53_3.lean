/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.UniversalHomeomorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AffineSpace
open AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

universe u

/- Example 67.53.3 (5): the map `X ⟶ 𝔸¹_k` is a universal homeomorphism. -/

/- Example 67.53.3 (1): the first arrow `𝔸¹_k ⟶ X` is étale surjective. -/

/- Example 67.53.3 (2): the second arrow `X ⟶ 𝔸¹_k` is universally injective. -/

/- Example 67.53.3 (3): the composition is the map `x ↦ x²`. -/

/- Example 67.53.3 (4): the composition is universally closed. -/

/- Example 67.53.3 (6): the map `X ⟶ 𝔸¹_k` is not separated. -/

