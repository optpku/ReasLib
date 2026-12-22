/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Presentation

/-!
# The non-representable quadratic quotient

This module records the fppf sheaf quotient `X = U / R` of the quadratic Galois cover by the
étale equivalence relation, together with its structure morphism `X → S` and geometric properties.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

/-- The identity object `S` over `S`. -/
@[expose] def baseAsOver (k : Type u) [Field k] : Over (Scheme.polynomialLine k) := Over.mk (𝟙 (Scheme.polynomialLine k))

/-- `baseAsOver` is the identity morphism of `S`, viewed in `Over S`. -/
theorem baseAsOver_eq (k : Type u) [Field k] : baseAsOver k = Over.mk (𝟙 (Scheme.polynomialLine k)) := rfl

/-- The unique map `U ⟶ S` in `Over S`. -/
private theorem coverToBase_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (cover k k').hom ≫ (baseAsOver k).hom = (cover k k').hom := by
  exact Category.comp_id _

/-- The unique map `U ⟶ S` in `Over S`. -/
def coverToBase (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    cover k k' ⟶ baseAsOver k :=
  Over.homMk ((cover k k').hom : (cover k k').left ⟶ (baseAsOver k).left) (coverToBase_w k k')

/-- The underlying scheme morphism of `coverToBase` is the structure map of the cover. -/
theorem coverToBase_left (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (coverToBase k k').left = (cover k k').hom := by
  unfold coverToBase
  rfl

/-- Every object of `Over S` has a unique map to `S` over `S`. -/
private theorem toBaseAsOver_w (k : Type u) [Field k] (T : Over (Scheme.polynomialLine k)) :
    T.hom ≫ (baseAsOver k).hom = T.hom := by
  exact Category.comp_id _

/-- The unique map from `T` to `S` over `S`. -/
def toBaseAsOver (k : Type u) [Field k] (T : Over (Scheme.polynomialLine k)) : T ⟶ baseAsOver k :=
  Over.homMk (T.hom : T.left ⟶ (baseAsOver k).left) (toBaseAsOver_w k T)

/-- `toBaseAsOver` is classified by the structure morphism of `T`. -/
theorem toBaseAsOver_left (k : Type u) [Field k] (T : Over (Scheme.polynomialLine k)) :
    (toBaseAsOver k T).left = T.hom := by
  unfold toBaseAsOver
  rfl

/-- The origin of `S`, as an object of `Over S`. -/
@[expose] def originBaseOver (k : Type u) [Field k] : Over (Scheme.polynomialLine k) := Over.mk (originBase k)

/-- `originBaseOver` is the origin morphism `Spec(k) ⟶ S`. -/
theorem originBaseOver_eq (k : Type u) [Field k] :
    originBaseOver k = Over.mk (originBase k) := rfl

/-- The origin of `U` as an object of `Over S`. -/
@[expose] def originOver (k k' : Type u) [Field k] [Field k'] [Algebra k k'] : Over (Scheme.polynomialLine k) :=
  Over.mk (originHom k k' ≫ (cover k k').hom)

/-- `originOver` is the composite `Spec(k') ⟶ U ⟶ S`. -/
theorem originOver_hom (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (originOver k k').hom = originHom k k' ≫ (cover k k').hom := rfl

/-- The origin of `S` as a morphism `Spec(k) ⟶ S` over `S`. -/
private theorem originToBase_w (k : Type u) [Field k] :
    originBase k ≫ (baseAsOver k).hom = (originBaseOver k).hom := by
  exact Category.comp_id _

/-- The origin of `S` as a morphism to `S` in `Over S`. -/
def originToBase (k : Type u) [Field k] : originBaseOver k ⟶ baseAsOver k :=
  Over.homMk (originBase k : (originBaseOver k).left ⟶ (baseAsOver k).left) (originToBase_w k)

/-- The underlying scheme morphism of `originToBase` is `originBase`. -/
theorem originToBase_left (k : Type u) [Field k] :
    (originToBase k).left = originBase k := by
  unfold originToBase
  rfl

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
