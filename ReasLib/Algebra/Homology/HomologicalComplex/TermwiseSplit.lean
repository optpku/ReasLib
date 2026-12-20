/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Termwise split morphisms of homological complexes

Termwise split monomorphisms and epimorphisms are canonical morphism properties of homological
complexes, independent of the indexing shape.  Naming them as `MorphismProperty`s lets finite
diagrams, localization arguments, and admissibility bridges share one interface.
-/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} (c : ComplexShape ι)

/-- The morphism property of being split monic in every degree. -/
@[stacks 014M "termwise split-monomorphism property"]
def termwiseSplitMono : MorphismProperty (HomologicalComplex C c) :=
  fun _ _ f ↦ ∀ i : ι, IsSplitMono (f.f i)

/-- The morphism property of being split epic in every degree. -/
@[stacks 014M "termwise split-epimorphism property"]
def termwiseSplitEpi : MorphismProperty (HomologicalComplex C c) :=
  fun _ _ f ↦ ∀ i : ι, IsSplitEpi (f.f i)

end HomologicalComplex
