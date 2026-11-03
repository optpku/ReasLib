/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure.WeightedExample
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.ClosedSubscheme
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

universe u v

/- Example 31.31.2: for `ℚ[x, y]` with weights two and three, the projective closure of
`(y ^ 2)` is `(y)`, but `(y)` is not the irrelevant-ideal saturation of `(y ^ 2)`. -/

/- The degree-one formula for the ideal recovered from a homogeneous projective subscheme. -/

/- The saturated homogeneous ideals are exactly the fixed points of projective closure. -/

/- The general formula applies the eventual degree-multiple condition separately to every
homogeneous component, using the period of explicit positive homogeneous generators. -/

/- On a homogeneous element, the componentwise closure recovers the source formula
for the degree-`n*d` part of its principal ideal. -/

/- A closed subscheme of a quasi-compact relative projective spectrum has the canonical
quotient presentation determined by its restricted ambient twists. -/

/- The positive homogeneous generators in the weighted example have period six. -/

/- The monomials `x ^ n * y` witness the failure of ordinary saturation. -/

