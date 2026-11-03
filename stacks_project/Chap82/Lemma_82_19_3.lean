/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.ProperPushforward.MeromorphicSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernFundamental

/-! # Proper pushforward of meromorphic divisors and first Chern intersection -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom

noncomputable section

universe u

/- Lemma 82.19.3: a proper dominant morphism of good integral algebraic spaces
of equal delta dimension pushes the divisor of a pulled-back nonzero meromorphic
section to the function-field degree times its divisor. -/

/- The first-Chern consequence of Lemma 82.19.3 is independent of a choice of
meromorphic section. The printed source has `f_*[Y]`; its proof explicitly uses
`f_*[X] = [R(X) : R(Y)] [Y]`, giving the well-typed identity below. -/

