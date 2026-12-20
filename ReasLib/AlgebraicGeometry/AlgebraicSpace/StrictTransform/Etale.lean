/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Étale localization of strict transforms

Blowups and strict transforms of algebraic spaces and quasi-coherent modules
commute with étale scheme localization. Module comparisons respect the
canonical quotient maps defining the strict transforms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B B' X V' : AlgebraicSpace S}
variable (Z : ClosedSubspace B) (b : B' ⟶ B) (f : X ⟶ B)
variable {U V : Over S} (α : ofOver U ⟶ X) (β : ofOver V ⟶ B) (h : U ⟶ V)
variable (v : V' ⟶ ofOver V)

/-- Two commutative squares induce a comparison between their fibre products. -/
def strictTransformAmbientMap (g' : V' ⟶ B')
    (wα : α ≫ f = ofOverMap h ≫ β) (wg' : g' ≫ b = v ≫ β) :
    pullback (ofOverMap h) v ⟶ pullback f b :=
  pullback.map (ofOverMap h) v f b α g' β wα.symm wg'.symm

/-- The fibre-product comparison projects to the given morphism on the first factor. -/
theorem strictTransformAmbientMap_fst (g' : V' ⟶ B')
    (wα : α ≫ f = ofOverMap h ≫ β) (wg' : g' ≫ b = v ≫ β) :
    strictTransformAmbientMap b f α β h v g' wα wg' ≫ pullback.fst f b =
      pullback.fst (ofOverMap h) v ≫ α := by
  exact pullback.lift_fst _ _ _

/-- The fibre-product comparison projects to the given morphism on the second factor. -/
theorem strictTransformAmbientMap_snd (g' : V' ⟶ B')
    (wα : α ≫ f = ofOverMap h ≫ β) (wg' : g' ≫ b = v ≫ β) :
    strictTransformAmbientMap b f α β h v g' wα wg' ≫ pullback.snd f b =
      pullback.snd (ofOverMap h) v ≫ g' := by
  exact pullback.lift_snd _ _ _

end AlgebraicGeometry.AlgebraicSpace
