/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction.Injective
public import ReasLib.AlgebraicGeometry.ChowGroup.SplittingPrinciple

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Lemma 42.43.1 (1): a finite family of finite locally free modules admits one projective flat
morphism of fixed relative dimension whose Chow pullback is injective after every base change and
on which every module has an invertible-quotient filtration of its rank. -/

/- Lemma 42.43.1 (2): universal injectivity of Chow pullback for a projective flat morphism
implies injectivity of restriction on Chow cohomology. -/

