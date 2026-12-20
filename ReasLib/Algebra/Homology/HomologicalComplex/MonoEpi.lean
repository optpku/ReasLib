/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/HomologicalComplexAbelian.lean
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-! # Degreewise monomorphisms and epimorphisms of complexes -/

@[expose] public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- **Stacks 010Y (2) and 0114 (2).** A morphism of complexes is a monomorphism if and only if it
is one in each degree. -/
@[stacks 010Y "(2)", stacks 0114 "(2)"]
lemma mono_iff_degreewise_mono [HasFiniteLimits C] (φ : K ⟶ L) :
    Mono φ ↔ ∀ i, Mono (φ.f i) :=
  ⟨fun _ i ↦ (eval C c i).map_mono φ, mono_of_mono_f φ⟩

/-- **Stacks 010Y (3) and 0114 (3).** A morphism of complexes is an epimorphism if and only if it
is one in each degree. -/
@[stacks 010Y "(3)", stacks 0114 "(3)"]
lemma epi_iff_degreewise_epi [HasFiniteColimits C] (φ : K ⟶ L) :
    Epi φ ↔ ∀ i, Epi (φ.f i) :=
  ⟨fun _ i ↦ (eval C c i).map_epi φ, epi_of_epi_f φ⟩

end HomologicalComplex

add_to_stacks 010Y "(1)" HomologicalComplex.instAbelian

add_to_stacks 0114 "(1)" HomologicalComplex.instAbelian

add_to_stacks 010Y "(4), for a short complex of complexes: exactness at the middle term is
exactness at the middle term in every degree."
  HomologicalComplex.exact_iff_degreewise_exact

add_to_stacks 0114 "(4)" HomologicalComplex.exact_iff_degreewise_exact
