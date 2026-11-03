/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.ClosedImmersion
import StacksCheckRecall

/-!
# Lemma 67.13.5

Small étale pushforward along a closed immersion of algebraic spaces is fully
faithful on sheaves of sets and on abelian sheaves, with essential image the
sheaves restricting to `*` off `Z` and the abelian sheaves supported on `|Z|`.
In both cases `i_small^{-1}` is a left inverse of `i_small,*`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory.Limits

universe u

/- Lemma 67.13.5: small étale direct image along a closed immersion is fully faithful,
with the stated essential images and invertible canonical counits. -/

