/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Limits/Shapes/Opposites/Equalizers.lean
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

/-! # Contravariant images of forks and duality of equalizers
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CategoryTheory.Limits.Fork

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Applying a contravariant functor to a fork produces a cofork. -/
def mapOp {X Y : C} {f g : X ⟶ Y} (s : Fork f g) (F : Cᵒᵖ ⥤ D) :
    Cofork (F.map f.op) (F.map g.op) :=
  Cofork.ofCocone (F.mapCocone s.op)

end CategoryTheory.Limits.Fork

open CategoryTheory.Limits

/-- Coequalizers in `C` correspond to equalizers of the opposite morphisms in `Cᵒᵖ`. -/
theorem CategoryTheory.hasCoequalizer_iff_hasEqualizer_op {D : Type*} [Category* D] {X Y : D}
    (f g : X ⟶ Y) : HasCoequalizer f g ↔ HasEqualizer f.op g.op := by
  refine ⟨fun _ ↦ hasLimit_of_iso (parallelPairOpIso f g).symm, fun _ ↦ ?_⟩
  have := hasLimit_of_iso (parallelPairOpIso f g)
  have : HasLimit (parallelPair f g).op :=
    hasLimit_of_equivalence_comp walkingParallelPairOpEquiv
  exact hasColimit_of_hasLimit_op (parallelPair f g)
