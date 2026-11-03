/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Moving
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 43.24.2: if closed subvarieties `C` and `X` of `ℙ(V)` intersect
properly and `T i` is a finite collection of closed subvarieties of `X`, then
there is a closed integral family over `ℙ¹` with zero fiber `C`, intersecting
`X × ℙ¹` properly, whose infinity fiber intersects every `T i` properly. -/

