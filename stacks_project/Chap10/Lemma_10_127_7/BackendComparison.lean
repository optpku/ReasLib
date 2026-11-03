/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import stacks_project.Chap10.Lemma_10_127_7.TensorDiagram

@[expose] public section

open CategoryTheory Limits
open Algebra.TensorProduct
open scoped TensorProduct

universe u v

noncomputable section

section

variable {A : Type u} [CommRing A]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} A) [HasColimit F]

/-- Helper for Lemma 10.127.7: transporting the original colimit cocone across the equivalence
`CommAlgCat A ≃ Under (CommRingCat.of A)` preserves the colimit property. -/
noncomputable abbrev tensor_base_change_equivalence_under_cocone_isColimit :
    IsColimit
      (((commAlgCatEquivUnder (CommRingCat.of A)).functor).mapCocone (colimit.cocone F)) := by
  -- Proof comment: equivalences preserve all colimits, so this first source-faithful transport
  -- is immediate.
  exact
    isColimitOfPreserves
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor)
      (colimit.isColimit F)

/-- Helper for Lemma 10.127.7: tensoring the `Under`-valued diagram with `S` preserves the
filtered colimit because `CommRingCat.tensorProd` is a left adjoint via pushout. -/
noncomputable abbrev tensor_base_change_backend_under_cocone_isColimit
    (S : Type u) [CommRing S] [Algebra A S] :
    IsColimit (tensor_base_change_backend_under_cocone (A := A) (J := J) F S) := by
  -- Route correction: instead of asking instance search to synthesize colimit preservation for
  -- `tensorProd` directly, transport the known left-adjoint structure along
  -- `tensorProdIsoPushout`.
  let _ :
      (CommRingCat.tensorProd (CommRingCat.of A) (CommRingCat.of S)).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso
      (CommRingCat.tensorProdIsoPushout (CommRingCat.of A) (CommRingCat.of S)).symm
  -- Proof comment: left adjoints preserve all colimits, so the backend tensor cocone stays
  -- colimiting after this second source-faithful transport.
  exact isColimitOfPreserves
    (CommRingCat.tensorProd (CommRingCat.of A) (CommRingCat.of S))
    (tensor_base_change_equivalence_under_cocone_isColimit (A := A) (J := J) F)

end
