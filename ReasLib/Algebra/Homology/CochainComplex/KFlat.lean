/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat cochain complexes

@stack 06XZ

This file exposes the cochain-complex compatibility predicates and specializations of the
shape-general notion in `HomologicalComplex.KFlat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace CochainComplex

section

variable {R : Type u} [CommRing R]

/-- A cochain complex of `R`-modules is termwise flat if each module `K^n` is flat. -/
@[stacks 064K "cochain-module compatibility predicate"]
def IsTermwiseFlat (K : CochainComplex (ModuleCat R) ℤ) : Prop :=
  ∀ n : ℤ, Module.Flat R (K.X n : Type u)

end

end CochainComplex

namespace CochainComplex

section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- A cochain complex is K-flat if totalized tensoring with it preserves acyclic cochain
complexes. -/
@[stacks 06XZ "cochain-complex form"]
abbrev IsKFlat (K : CochainComplex C ℤ) : Prop :=
  HomologicalComplex.IsKFlat K

end

end CochainComplex
