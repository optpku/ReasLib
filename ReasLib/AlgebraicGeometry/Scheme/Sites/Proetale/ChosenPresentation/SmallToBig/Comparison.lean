/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Sites.Topos.Composition

/-!
# Small and big pro-étale geometric morphisms

Base change on chosen small pro-étale sites induces a geometric morphism.
Its comparison with big-slice base change and relocalization is given by
canonical natural isomorphisms.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite.SmallToBig

end AlgebraicGeometry.ChosenBigProetaleSite.SmallToBig
