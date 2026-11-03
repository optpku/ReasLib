/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Flat
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 31.30.6: let `p : X ⟶ S` be presented as the relative projective spectrum of a
quasi-coherent graded `𝒪_S`-algebra. If its nonnegative degree pieces are flat for all
sufficiently large degrees, then `p` and every integral twist are flat over `S`. -/

