/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.RelativeEquivalence

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Definition 57.15.1: for smooth proper morphisms `X → S` and `Y → S`, a
perfect derived object `K` on `X ×_S Y` is the Fourier--Mukai kernel of a
relative equivalence from `X` to `Y` over `S` if and only if there exists a
perfect inverse kernel `K'` on `Y ×_S X` whose derived convolutions recover
the relative diagonals `Δ_{X/S,*} 𝒪_X` and `Δ_{Y/S,*} 𝒪_Y`. Equivalently,
the isomorphism class of `K` is invertible in the category of Section 57.14. -/

