/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.Algebra.PolynomialSite

/-!
# Cosimplicial evaluation on polynomial augmentations

A simplicial polynomial `A`-algebra augmented to `B` determines a cosimplicial object
of `PolynomialSite A B`. A trivial Kan fibration on underlying simplicial sets gives
pointlike mapping spaces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open SSet.modelCategoryQuillen

universe u

namespace Algebra.PolynomialSite

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {P : SimplicialObject (CommAlgCat.{u} A)}
variable (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B))
variable (hP : ∀ n, IsPolynomial A (P.obj n))

/-- The underlying simplicial-set map of an augmentation of simplicial `A`-algebras. -/
def underlyingSSetMap :
    P ⋙ forget (CommAlgCat.{u} A) ⟶
      (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B) ⋙ forget (CommAlgCat.{u} A) :=
  Functor.whiskerRight ε (forget (CommAlgCat.{u} A))

end Algebra.PolynomialSite
