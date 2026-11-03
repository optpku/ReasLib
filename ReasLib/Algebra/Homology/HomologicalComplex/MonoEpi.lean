/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise monomorphisms and epimorphisms of homological complexes

This module packages the converse direction to the core constructors
`HomologicalComplex.mono_of_mono_f` and `HomologicalComplex.epi_of_epi_f` into degreewise
characterizations valid for every complex shape.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w u' v'

namespace HomologicalComplex

variable {A : Type u} [Category.{v} A]
variable {ι : Type w} {c : ComplexShape ι}

section Mono

variable [HasZeroMorphisms A] [HasPullbacks A]

end Mono

section Epi

variable [HasZeroMorphisms A] [HasPushouts A]

end Epi

end HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {A : Type u'} [Category.{v'} A] [HasZeroMorphisms A]
variable {ι : Type w} {c : ComplexShape ι}

end CategoryTheory.Functor

