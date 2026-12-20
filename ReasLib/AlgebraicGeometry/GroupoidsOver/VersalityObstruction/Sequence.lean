/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResidueFieldSkyscraper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Infinite first-order thickenings detecting failure of versality

On a locally Noetherian base, a groupoid fibration with (RS*) that fails to be
versal at infinitely many pairwise non-specializing finite type points of an
affine finite-type source admits an infinite chain of first-order thickenings
with residue-field kernels and no local retractions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open RingedSpace.Module
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- Existence of an open neighbourhood `W ⊆ T` of the image of `u` and a
morphism `β : y|_W ⟶ x` such that the restriction `ρ` of `φ : x ⟶ y` to
`U ∩ W` satisfies `ρ ≫ β` equal to the canonical morphism `x|_{U ∩ W} ⟶ x`. -/
def existsLocalRetraction {S U T : Scheme.{u}} {X : GroupoidsOver S}
    {hU : U ⟶ S} {hT : T ⟶ S} {i : U ⟶ T} (hi : i ≫ hT = hU)
    {x y : X.total} (hx : X.p.obj x = Over.mk hU) (hy : X.p.obj y = Over.mk hT)
    (φ : x ⟶ y) (u : U) : Prop :=
  ∃ (W : T.Opens), i.base u ∈ W ∧
    ∃ (β : (Chosen.reindexObj X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩).1 ⟶ x)
      (ρ : (Chosen.reindexObj X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩).1 ⟶
        (Chosen.reindexObj X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩).1),
      X.p.IsHomLift (Over.homMk (i ∣_ W) (by
            change (i ∣_ W) ≫ (W.ι ≫ hT) = (i ⁻¹ᵁ W).ι ≫ hU
            rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hi]) :
              Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk (W.ι ≫ hT)) ρ ∧
        ρ ≫ Chosen.cartesianHom X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩ =
          Chosen.cartesianHom X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩ ≫ φ ∧
        ρ ≫ β =
          Chosen.cartesianHom X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩

/-- A local retraction exists exactly when an open neighbourhood of the image
point admits a morphism back whose composite with the restricted original
morphism is the canonical restriction morphism. -/
theorem existsLocalRetraction_iff {S U T : Scheme.{u}} {X : GroupoidsOver S}
    {hU : U ⟶ S} {hT : T ⟶ S} {i : U ⟶ T} (hi : i ≫ hT = hU)
    {x y : X.total} (hx : X.p.obj x = Over.mk hU) (hy : X.p.obj y = Over.mk hT)
    (φ : x ⟶ y) (u : U) :
    existsLocalRetraction hi hx hy φ u ↔
      ∃ (W : T.Opens), i.base u ∈ W ∧
        ∃ (β : (Chosen.reindexObj X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩).1 ⟶ x)
          (ρ : (Chosen.reindexObj X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩).1 ⟶
            (Chosen.reindexObj X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩).1),
          X.p.IsHomLift (Over.homMk (i ∣_ W) (by
            change (i ∣_ W) ≫ (W.ι ≫ hT) = (i ⁻¹ᵁ W).ι ≫ hU
            rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hi]) :
              Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk (W.ι ≫ hT)) ρ ∧
            ρ ≫ Chosen.cartesianHom X.p (Over.homMk W.ι rfl : Over.mk (W.ι ≫ hT) ⟶ Over.mk hT) ⟨y, hy⟩ =
              Chosen.cartesianHom X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩ ≫ φ ∧
            ρ ≫ β =
              Chosen.cartesianHom X.p (Over.homMk (i ⁻¹ᵁ W).ι rfl : Over.mk ((i ⁻¹ᵁ W).ι ≫ hU) ⟶ Over.mk hU) ⟨x, hx⟩ :=
  Iff.rfl

end AlgebraicGeometry.GroupoidsOver
