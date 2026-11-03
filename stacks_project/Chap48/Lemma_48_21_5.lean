/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.TrdegBound
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/- Lemma 48.21.5 (1): if the target stalk at `f x` is Cohen–Macaulay and the
residue-field transcendence degree at every generic point specializing to `x` is at most `r`,
then a nontrivial degree-`i` cohomology stalk of `f⁺!𝒪_Y` forces `-(r : ℤ) ≤ i`. -/

/- Lemma 48.21.5 (2): under the same Cohen–Macaulay and generic-point
transcendence-degree hypotheses, the degree `-r` cohomology stalk of `f⁺!𝒪_Y` satisfies
Serre's condition `(S₂)` over `𝒪_{X, x}`. -/

