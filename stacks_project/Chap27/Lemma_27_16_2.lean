/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

universe u

/- Lemma 27.16.2: in Situation 27.15.1, if `S` is affine, then the degree-`d`
functor associated to `(d, S, 𝒜)` is represented by the degree-`d` open subscheme of
`Proj(Γ(S, 𝒜))`. -/

