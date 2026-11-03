/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution.PureExt
public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Resolution.HomComplex
import stacks_project.Chap46.Definition_46_8_8_PureInjectiveResolution
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

/- Lemma 46.8.9 (1): positive-degree pure extension modules vanish when the target module is
pure injective. -/

/- Lemma 46.8.9 (2): positive-degree pure extension modules vanish when the source module is
pure projective. -/

/- Lemma 46.8.9 (3): in particular, positive-degree pure extension modules vanish when the
source module is finitely presented. -/

/- Lemma 46.8.9 (4): a pure projective resolution computes the pure extension module as the
corresponding cohomology module of its Hom complex. -/

