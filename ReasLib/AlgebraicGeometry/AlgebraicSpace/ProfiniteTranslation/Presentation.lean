/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.LocallyConstant.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction
public import ReasLib.Topology.LocallyConstant.Algebra

/-!
# Affine profinite translation presentation

This module records the affine scheme `Y = Spec(LocallyConstant G k)` of a
profinite group over a field, the discrete coproduct `Γ = ∐_G Spec(k)`, and the left
translation action used to present the quotient algebraic space `X = Y / Γ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

/-- The base scheme `Spec(k)`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The coordinate ring of locally constant `k`-valued maps on a profinite group. -/
abbrev coordRing (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Type u :=
  LocallyConstant G k

/-- The structure morphism of the coordinate ring as a `k`-algebra. -/
def algebraHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    CommRingCat.of k ⟶ CommRingCat.of (coordRing k G) :=
  CommRingCat.ofHom (algebraMap k (coordRing k G))

/-- `algebraHom` is `algebraMap` of the locally constant coordinate ring. -/
theorem algebraHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    algebraHom k G = CommRingCat.ofHom (algebraMap k (coordRing k G)) := by rfl

/-- The affine scheme `Y = Spec(LocallyConstant G k)` over `Spec(k)`. -/
abbrev YOver (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Over (base k) :=
  OverSpec.affine (algebraHom k G)

/-- `YOver` is the affine object associated to `algebraHom`. -/
theorem YOver_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    YOver k G = OverSpec.affine (algebraHom k G) := by rfl

/-- The underlying scheme of `YOver` is the spectrum of the coordinate ring. -/
theorem YOver_left (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    (YOver k G).left = Spec (CommRingCat.of (coordRing k G)) := by rfl

/-- The structure morphism of `YOver` is `Spec.map` of `algebraHom`. -/
theorem YOver_hom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    (YOver k G).hom = Spec.map (algebraHom k G) := by rfl

/-- The affine scheme `Y` is reduced. -/
instance instIsReduced_Y (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    AlgebraicGeometry.IsReduced (YOver k G).left := by
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (coordRing k G)))
  infer_instance

/-- Precomposition of locally constant functions along left multiplication by `g`. -/
def translateRingHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    coordRing k G →+* coordRing k G :=
  LocallyConstant.comapRingHom (ContinuousMap.mulLeft g)

/-- `translateRingHom` is `comap` along left multiplication. -/
theorem translateRingHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translateRingHom k G g = LocallyConstant.comapRingHom (ContinuousMap.mulLeft g) := by rfl

/-- The scheme morphism of left translation by `g` on `Y`. -/
def translateLeft (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    (YOver k G).left ⟶ (YOver k G).left :=
  Spec.map (CommRingCat.ofHom (translateRingHom k G g))

/-- `translateLeft` is `Spec.map` of precomposition along left multiplication. -/
theorem translateLeft_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translateLeft k G g = Spec.map (CommRingCat.ofHom (translateRingHom k G g)) := by rfl

/-- The discrete coproduct `Γ = ∐_G Spec(k)` over `Spec(k)`. -/
def ΓOver (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Over (base k) :=
  ∐ fun _ : G ↦ Over.mk (𝟙 (base k))

/-- `ΓOver` is the coproduct of copies of `Spec(k)` indexed by `G`. -/
theorem ΓOver_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓOver k G = ∐ fun _ : G ↦ Over.mk (𝟙 (base k)) := by rfl

/-- The structure morphism of `Γ` over `Spec(k)`, as a morphism of over-objects. -/
def ΓToBase (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓOver k G ⟶ Over.mk (𝟙 (base k)) :=
  Sigma.desc fun _ : G ↦ 𝟙 (Over.mk (𝟙 (base k)))

/-- `ΓToBase` is the coproduct fold of identities. -/
theorem ΓToBase_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓToBase k G = Sigma.desc fun _ : G ↦ 𝟙 (Over.mk (𝟙 (base k))) := by rfl

/-- Evaluation of locally constant functions at the identity of `G`. -/
def originRingHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : coordRing k G →+* k :=
  LocallyConstant.evalRingHom (1 : G)

/-- `originRingHom` is evaluation at `1`. -/
theorem originRingHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    originRingHom k G = LocallyConstant.evalRingHom (1 : G) := by rfl

/-- The scheme morphism `Spec(k) ⟶ Y` associated to the origin of `G`. -/
def originLeft (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    base k ⟶ (YOver k G).left :=
  Spec.map (CommRingCat.ofHom (originRingHom k G))

/-- `originLeft` is `Spec.map` of evaluation at `1`. -/
theorem originLeft_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    originLeft k G = Spec.map (CommRingCat.ofHom (originRingHom k G)) := by rfl

end AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation
