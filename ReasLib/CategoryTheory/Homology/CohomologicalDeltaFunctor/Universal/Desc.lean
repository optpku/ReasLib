/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universal Extension of Degree-Zero Transformations

A universal cohomological delta functor has a canonical chosen extension of
every degree-zero natural transformation.  The choice is exposed only through
its specification and uniqueness API.
-/

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.IsUniversal

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- The chosen extension of a degree-zero natural transformation out of a
universal cohomological delta functor. -/
@[stacks 010S "universal extension of a degree-zero transformation"]
noncomputable def desc {F G : CohomologicalDeltaFunctor A B} [IsUniversal F]
    (t : (F.F 0).obj ⟶ (G.F 0).obj) : Hom F G :=
  Classical.choose (IsUniversal.existsUnique_hom G t)

end CategoryTheory.CohomologicalDeltaFunctor.IsUniversal
