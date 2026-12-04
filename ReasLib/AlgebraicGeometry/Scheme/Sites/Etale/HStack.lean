/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Limits
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Étale sheaf pullback and stacks on h sites

This module re-exports pullback of set-valued sheaves on small étale sites,
chosen presentations of the big h site and their slices, and categorical
tools for descent in groupoids.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.EtaleSheaf

end AlgebraicGeometry.Scheme.EtaleSheaf
