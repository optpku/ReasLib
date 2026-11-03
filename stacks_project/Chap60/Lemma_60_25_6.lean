/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Frobenius.Relative
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Crystalline
open SheafOfModules

universe u

/- Lemma 60.25.6 (1): if `f : X ⟶ S` is smooth of relative dimension `d` in prime
characteristic `p`, then the relative Frobenius `F_{X/S}` is an iterated
`α_p`-cover. -/

/- Lemma 60.25.6 (2): if `f : X ⟶ S` is smooth of relative dimension `d` in prime
characteristic `p`, then the relative Frobenius `F_{X/S}` has degree `p ^ d`. -/

/- Lemma 60.25.6 (3): for every quasi-coherent crystal on the Frobenius twist,
the kernel of relative Frobenius pullback on `H^i` is annihilated by
`p ^ (d * (i + 1))`. -/

/- Lemma 60.25.6 (4): for every quasi-coherent crystal on the Frobenius twist,
the cokernel of relative Frobenius pullback on `H^i` is annihilated by
`p ^ (d * (i + 1))`. -/

