/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.NoDeformations
public import stacks_project.Chap57.Definition_57_15_1_Kernel
public import stacks_project.Chap57.Lemma_57_16_3

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

/- Lemma 57.16.4: if `Y → S` is smooth proper over a finite-type `k`-scheme with
`k`-rational point `s`, `X = Y_s × S` is the constant family, and a relative
Fourier--Mukai kernel `K` from `X` to `Y` restricts along
`Y_s ×_S Y_s ⟶ X ×_S Y` to the diagonal kernel `Δ_{Y_s/k,*} 𝒪_{Y_s}`, then `Y`
is isomorphic to that constant family over some open neighbourhood of `s`. -/

