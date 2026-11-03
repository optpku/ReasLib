/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.Unobstructed
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

/- Lemma 93.16.4: A separated finite-type local complete-intersection scheme over
`k`, of dimension at most one and smooth except at finitely many points, has an
unobstructed deformation category. -/

