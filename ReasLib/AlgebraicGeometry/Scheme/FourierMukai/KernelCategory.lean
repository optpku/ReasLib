/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses

/-!
# Smooth proper schemes and products for kernel convolution

A `FourierMukaiObject S` is a scheme over a fixed base `S` whose
structure morphism is smooth and proper. For three such objects, this
module constructs the iterated fiber product used for convolution of
relative kernels, together with its projections to the product of the
first two factors and to the third factor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A smooth proper scheme over a fixed base scheme. -/
def FourierMukaiObject (S : Scheme.{u}) :=
  {A : Over S // Smooth A.hom ∧ IsProper A.hom}

/-- A smooth proper morphism defines a smooth proper object over its target. -/
def FourierMukaiObject.mk {S : Scheme.{u}} (scheme : Scheme.{u})
    (hom : scheme ⟶ S) (smooth : Smooth hom) (proper : IsProper hom) :
    FourierMukaiObject S :=
  ⟨Over.mk hom, ⟨smooth, proper⟩⟩

/-- The underlying scheme of a smooth proper object over a base. -/
def FourierMukaiObject.scheme {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Scheme.{u} :=
  X.1.left

/-- The structure morphism of a smooth proper object to its base. -/
def FourierMukaiObject.hom {S : Scheme.{u}} (X : FourierMukaiObject S) :
    X.scheme ⟶ S :=
  X.1.hom

/-- The structure morphism of a smooth proper object is smooth. -/
@[reducible]
def FourierMukaiObject.smooth {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Smooth X.hom :=
  X.2.1

/-- The structure morphism of a smooth proper object is proper. -/
@[reducible]
def FourierMukaiObject.proper {S : Scheme.{u}} (X : FourierMukaiObject S) :
    IsProper X.hom :=
  X.2.2

/-- The canonical triple fibre product used to convolve two relative kernels. -/
noncomputable def FourierMukaiObject.tripleProduct
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) : Scheme.{u} :=
  Limits.pullback
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

/-- The first projection from the canonical triple product to `X ×_S Y`. -/
noncomputable def FourierMukaiObject.convolutionP12
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Limits.pullback X.hom Y.hom :=
  Limits.pullback.fst
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

/-- The last projection from the canonical triple product to `Z`. -/
noncomputable def FourierMukaiObject.convolutionP3
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Z.scheme :=
  Limits.pullback.snd
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

