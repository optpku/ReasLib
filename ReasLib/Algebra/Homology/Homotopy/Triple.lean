/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Endpoint triples for homotopies

This leaf packages the elementary functorial data carried by a pair of maps of homological
complexes together with a homotopy between them.  It deliberately does not assume a particular
complex shape or use a cylinder construction.
-/

open CategoryTheory

universe w v u

namespace HomologicalComplex

variable {ι : Type w} {C : Type u} [Category.{v} C] [Preadditive C]
variable {c : ComplexShape ι}
variable {A B D E : HomologicalComplex C c}

/-- A pair of maps of homological complexes together with a homotopy between the two maps. -/
@[ext, stacks 01A2 "endpoint maps equipped with a chain homotopy"]
structure HomotopyTriple (A B : HomologicalComplex C c) where
  left : A ⟶ B
  right : A ⟶ B
  homotopy : Homotopy left right

namespace HomotopyTriple

/-- Postcomposition of both endpoints and their connecting homotopy. -/
@[stacks 01A2 "postcomposition of homotopy triples"]
def postcomp (g : B ⟶ D) : HomotopyTriple A B → HomotopyTriple A D
  | ⟨left, right, homotopy⟩ =>
      { left := left ≫ g
        right := right ≫ g
        homotopy := homotopy.compRight g }

/-- The morphism in `Type` induced by postcomposition of homotopy triples. -/
@[stacks 01A2 "postcomposition map of homotopy triples"]
def postcompMap (g : B ⟶ D) : HomotopyTriple A B ⟶ HomotopyTriple A D :=
  TypeCat.ofHom (postcomp g)

/-- Precomposition of both endpoints and their connecting homotopy. -/
@[stacks 01A2 "precomposition of homotopy triples"]
def precomp (f : A ⟶ B) : HomotopyTriple B D → HomotopyTriple A D
  | ⟨left, right, homotopy⟩ =>
      { left := f ≫ left
        right := f ≫ right
        homotopy := homotopy.compLeft f }

/-- The morphism in `Type` induced by precomposition of homotopy triples. -/
@[stacks 01A2 "precomposition map of homotopy triples"]
def precompMap (f : A ⟶ B) : HomotopyTriple B D ⟶ HomotopyTriple A D :=
  TypeCat.ofHom (precomp f)

end HomotopyTriple

end HomologicalComplex
