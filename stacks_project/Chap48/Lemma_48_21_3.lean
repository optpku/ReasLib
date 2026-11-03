/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FiberDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/- Lemma 48.21.3: If the degree-`i` cohomology stalk at `x` of the compactification
model of `f⁺!𝒪_Y` is nontrivial, then `-(d : ℤ) ≤ i`, where `d` is the local dimension
at `x` of the fibre of `f` over `f x`. -/

