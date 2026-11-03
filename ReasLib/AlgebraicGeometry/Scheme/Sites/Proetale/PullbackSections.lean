/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Sheafification
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections of small pro-étale inverse images

The canonical colimit comparison for an inverse image of a sheaf of sets is
an isomorphism on affine weakly contractible objects.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt
