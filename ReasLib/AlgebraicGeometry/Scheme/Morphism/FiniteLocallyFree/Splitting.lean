/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Split finite locally free morphisms

This file records morphisms which are set-theoretically split by finitely many
closed subschemes and embeddings into finite locally free morphisms of this form.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism is set-theoretically split by closed subschemes if finitely many closed
subschemes cover its source on points and each maps isomorphically to the target. -/
def IsSetTheoreticallySplitByClosedSubschemes
    {X Z : Scheme.{u}} (g : Z ⟶ X) : Prop :=
  ∃ (m : ℕ) (piece : Fin m → Z.IdealSheafData),
    (∀ j, IsIso ((piece j).subschemeι ≫ g)) ∧
      ∀ z : Z, ∃ j : Fin m, z ∈ ((piece j).support : Set Z)

/-- A morphism has a split finite locally free embedding if it is a closed subscheme, over its
target, of a finite locally free morphism set-theoretically split by closed subschemes. -/
def HasSplitFiniteLocallyFreeEmbedding
    {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Y ⟶ Z) (g : Z ⟶ X),
    IsClosedImmersion i ∧
      i ≫ g = f ∧
      IsFiniteLocallyFree g ∧
      g.IsSetTheoreticallySplitByClosedSubschemes

end AlgebraicGeometry.Scheme.Hom
