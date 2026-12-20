/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.CategoryTheory.GradedObject.Homology

/-!
# Quasi-isomorphisms of complexes of graded objects
-/

@[expose] public section

namespace CategoryTheory.GradedObject

variable {C : Type*} [Category* C] [Abelian C] {β : Type*}

/-- Evaluation in all degrees detects quasi-isomorphisms of short complexes. -/
lemma shortComplex_quasiIso_iff {S T : ShortComplex (GradedObject β C)} (f : S ⟶ T) :
    ShortComplex.QuasiIso f ↔ ∀ b, ShortComplex.QuasiIso ((eval b).mapShortComplex.map f) := by
  refine ⟨fun _ _ => inferInstance, fun hf => ?_⟩
  rw [ShortComplex.quasiIso_iff]
  refine isIso_of_isIso_apply _ (hf := ?_)
  intro b
  exact ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso (eval b))).app (Arrow.mk f))).1
    ((ShortComplex.quasiIso_iff _).1 (hf b))

variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (GradedObject β C) c}

/-- The map on homology at a fixed index is invertible iff it is so in each grading. -/
lemma quasiIsoAt_iff_componentwise (f : K ⟶ L) (i : ι) :
    QuasiIsoAt f i ↔ ∀ b, QuasiIsoAt (((eval b).mapHomologicalComplex c).map f) i := by
  simp only [quasiIsoAt_iff, shortComplex_quasiIso_iff]
  rfl

/-- A map of complexes of graded objects is a quasi-isomorphism iff it is so in each degree. -/
lemma quasiIso_iff_componentwise (f : K ⟶ L) :
    QuasiIso f ↔ ∀ b, QuasiIso (((eval b).mapHomologicalComplex c).map f) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_componentwise]
  exact forall_comm

end CategoryTheory.GradedObject
