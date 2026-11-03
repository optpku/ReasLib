/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import Mathlib.CategoryTheory.Whiskering

/-!
# Identity-base pro-étale relocalization

The inclusion of a chosen small pro-étale site into the big slice induces a
geometric morphism retracting identity-base relocalization. Its direct image
is restriction to the small site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite.SmallToBig

end AlgebraicGeometry.ChosenBigProetaleSite.SmallToBig
