/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import ReasLib.CategoryTheory.Linear.Opposite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy

/-!
# Enriched Hom-complex functoriality

This file owns precomposition, postcomposition, the enriched Hom bifunctor, and the concrete
cochain map induced by a differential graded functor. Cohomology and derived-category images live
in separate leaves, so chain-level consumers do not import localization or representative-choice
machinery.
-/

@[expose] public section

noncomputable section

universe u v w h z

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedCategory.HomComplex

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w}
variable [DA : DifferentialGradedCategory.{u, v, h} R A]
variable [DB : DifferentialGradedCategory.{u, w, h} R B]

private theorem map_castHom (F : DgFunctor R A B) {X Y : A} {i j : ℤ}
    (hij : i = j) (f : X ⟶[i] Y) :
    F.map (castHom hij f) = castHom hij (F.map f) := by
  cases hij
  rfl

end DifferentialGradedCategory.HomComplex
