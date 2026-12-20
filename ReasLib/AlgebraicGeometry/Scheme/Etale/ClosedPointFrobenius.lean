/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Etale.FrobeniusStalk

/-!
# Geometric Frobenius on stalks at closed points

This module defines the canonical geometric point over a closed point of a
finite-type scheme over a finite field, and the action of residue-field
geometric Frobenius on small-étale and derived stalks.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.MonoidalCategory
open GrothendieckTopology.Point
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {Λ : Type u} [CommRing Λ]
variable [HasColimitsOfSize.{u, u} (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ {Y : Scheme.{u}},
    HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [IsNoetherianRing Λ]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension P]

/-- The prime field acts on `κ(x)` through the structure morphism of `X` over `k`. -/
instance residueFieldAlgebra_zmod (X : SchemeOverField k) (x : X.left) :
    Algebra (ZMod p) (X.left.residueField x) :=
  ((algebraMap k (X.left.residueField x)).comp (algebraMap (ZMod p) k)).toAlgebra

/-- The canonical geometric point over a closed point, with source field the
algebraic closure of the residue field. -/
def geometricPointOverClosedPoint (X : SchemeOverField k)
    (x : closedPoints X.left) : GeometricPoint X.left :=
  GeometricPoint.of (AlgebraicClosure (X.left.residueField x.1))
    (Spec.map (CommRingCat.ofHom
        (algebraMap (X.left.residueField x.1)
          (AlgebraicClosure (X.left.residueField x.1)))) ≫
      X.left.fromSpecResidueField x.1)

/-- Galois conjugation of the canonical geometric point over a closed point. -/
def geometricPointGaloisIsoClosed [Fintype k] (X : SchemeOverField k)
    [Scheme.Hom.FiniteType X.hom] (x : closedPoints X.left)
    (σ : Gal(AlgebraicClosure (X.left.residueField x.1)/X.left.residueField x.1)) :
    Over.mk (geometricPointOverClosedPoint X x).hom ≅
      Over.mk (geometricPointOverClosedPoint X x).hom :=
  Over.isoMk (specGaloisIso σ) (by
    change FieldExtension.Galois.baseAut (X.left.residueField x.1)
      (AlgebraicClosure (X.left.residueField x.1)) σ ≫
      (FieldExtension.specMap (X.left.residueField x.1)
        (AlgebraicClosure (X.left.residueField x.1)) ≫
        X.left.fromSpecResidueField x.1) = _
    rw [← Category.assoc, FieldExtension.Galois.baseAut_over]
    rfl)

/-- Small-étale stalk functor of sheaves of `Λ`-modules at the canonical
geometric point over a closed point. -/
def geometricStalkFunctorClosed {X : SchemeOverField k}
    (x : closedPoints X.left) :
    Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} Λ :=
  (GeometricPoint.toSmallEtalePoint (geometricPointOverClosedPoint X x)).sheafFiber

/-- The geometric stalk of a small-étale sheaf of `Λ`-modules at the canonical
geometric point over a closed point. -/
def geometricStalkClosed {X : SchemeOverField k}
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (x : closedPoints X.left) : ModuleCat.{u} Λ :=
  (geometricStalkFunctorClosed x).obj F

end AlgebraicGeometry.SchemeOverField
