/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.RootsOfUnity.GroupScheme
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Monoidal.Grp.MulBy
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall

/-!
# Étale cohomology of the multiplicative group

We define the multiplicative group over a field by base change from the integers and give
models for the punctured affine line using Laurent polynomials and for the twice-punctured
projective line using the intersection of its two standard affine charts.

On the small étale site of the multiplicative group, we set up degree-one cohomology with
constant `ZMod n` coefficients. A character from the group of `n`th roots of unity to the
additive group `ZMod n` induces a morphism between the corresponding constant sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry.Scheme.AssociatedModule
open Opposite
open CartesianMonoidalCategory
noncomputable section

universe u

namespace AlgebraicGeometry.EtaleCohomology.MultiplicativeGroup

open AlgebraicGeometry.MultiplicativeGroup
open AlgebraicGeometry.RootsOfUnity
open AlgebraicGeometry.GroupScheme
open AlgebraicGeometry.ProjectiveLine
open AlgebraicGeometry.Scheme

/-- Scalar restriction `ULift ℤ → k`. -/
def uliftIntRingHom (k : Type u) [CommRing k] : ULift.{u} ℤ →+* k :=
  (algebraMap ℤ k).comp ULift.ringEquiv.toRingHom

/-- The canonical algebra structure obtained by restricting integral scalars. -/
instance uliftIntAlgebra (k : Type u) [CommRing k] : Algebra (ULift.{u} ℤ) k :=
  (uliftIntRingHom k).toAlgebra

/-- Laurent polynomials over lifted integers carry their coefficient algebra structure. -/
instance laurentOverULiftInt : Algebra (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) :=
  RingHom.toAlgebra LaurentPolynomial.C

/-- The multiplicative group scheme over a field, as the defining fibre product. -/
abbrev Gm (k : Type u) [Field k] : Scheme.{u} :=
  pullback overInt.hom (specULiftZIsTerminal.from (Spec (CommRingCat.of k)))

/-- The Laurent-polynomial model of the punctured affine line over `k`. -/
abbrev puncturedAffineLine (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (LaurentPolynomial k))

/-- The open `D₊(X) ∩ D₊(Y)` on `ℙ¹_k`, i.e. the complement of `{0, ∞}`. -/
abbrev puncturedProjectiveLine (k : Type u) [Field k] : Scheme.{u} :=
  (chartX k ⊓ chartY k).toScheme

/-- The constant étale sheaf of coefficients `ZMod n`. -/
abbrev constantZModSheaf (S : Scheme.{u}) (n : ℕ) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))

/-- Degree-one étale cohomology of `𝔾ₘ,k` with constant `ZMod n` coefficients. -/
abbrev h1Constant (k : Type u) [Field k] (n : ℕ)
    [HasSheafify (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1})] :
    Type (u + 1) :=
  (constantZModSheaf (Gm k) n).H 1

variable (n : ℕ)

variable {k : Type u} [Field k]
variable [HasSheafify (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1})]

variable [IsAlgClosed k]

variable {k' : Type u} [Field k'] [IsAlgClosed k'] [Algebra k k']
variable [HasSheafify (Gm k').smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf (Gm k').smallEtaleTopology AddCommGrpCat.{u + 1})]

section CoefficientCoordinates

omit [HasSheafify (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1}]
  [HasExt.{u + 1} (Sheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1})]

end CoefficientCoordinates

/-- Constant sheaf of `μₙ(k)` on the small étale site of `𝔾ₘ,k`. -/
abbrev constantRootsSheaf :
    Sheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n k))))

/-- The structure morphism `𝔾ₘ,k ⟶ Spec k`. -/
def gmToSpec (k : Type u) [Field k] :
    Gm k ⟶ Spec (CommRingCat.of k) :=
  pullback.snd overInt.hom (specULiftZIsTerminal.from (Spec (CommRingCat.of k)))

/-- Global functions of an étale object over `𝔾ₘ,k` receive the structure map from `k`. -/
def etaleStructureRingHom (U : (Gm k).Etale) : k →+* Γ(U.left, ⊤) :=
  CommRingCat.Hom.hom
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (U.hom ≫ gmToSpec k).appTop)

/-- The terminal object of the small étale site of `𝔾ₘ,k`. -/
abbrev gmEtaleTerminal (k : Type u) [Field k] : (Gm k).Etale :=
  ⊤_ (Gm k).Etale

/-- A character of roots of unity induces a morphism of constant coefficient sheaves. -/
def constantRootsToZMod (character : Additive (rootsOfUnity n k) →+ ZMod n) :
    constantRootsSheaf (k := k) (n := n) ⟶ constantZModSheaf (Gm k) n :=
  (constantSheaf (Gm k).smallEtaleTopology AddCommGrpCat.{u + 1}).map
    (AddCommGrpCat.ofHom
      ((AddEquiv.ulift.symm.toAddMonoidHom.comp character).comp
        AddEquiv.ulift.toAddMonoidHom))

end AlgebraicGeometry.EtaleCohomology.MultiplicativeGroup

end
