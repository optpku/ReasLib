/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Situation 28.28.1: for an ample invertible module `L` on a scheme `X`, the projective
spectrum of its tensor-power section ring admits the canonical morphism from `X`, together with
the canonical graded comparison from pulled-back projective twists to the integral powers of
`L`. -/

