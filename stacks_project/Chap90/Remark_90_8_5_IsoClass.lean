/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.ToIsoClass
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassCopresheaf
public import stacks_project.Chap90.Definition_90_7_3_ArtinianLocal
public import stacks_project.Chap90.Remarks_90_5_2_Grothendieck
public import stacks_project.Chap90.Remarks_90_5_2_IsoClass

/-!
# Canonical morphism to fibrewise isomorphism classes

A category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` has a canonical
based morphism to the category of elements of its fibrewise isomorphism-class functor.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Canonical morphism to fibrewise isomorphism classes. -/

