/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.BaseChange
public import ReasLib.CategoryTheory.Sites.Over.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

/- Lemma 61.12.18 (1): for a cartesian square in a chosen big pro-étale site,
pulling the big direct image `f_big,*` back along the relocalization `i_g`
agrees with first pulling back along `i_g'` and then applying the small
direct image `f'_small,*`. -/

/- Lemma 61.12.18 (2): for a cartesian square in a chosen big pro-étale site,
pulling the big direct image `f_big,*` back along `g_big` agrees with first
pulling back along `g'_big` and then applying the big direct image
`f'_big,*`. -/

end AlgebraicGeometry.ChosenBigProetaleSite
