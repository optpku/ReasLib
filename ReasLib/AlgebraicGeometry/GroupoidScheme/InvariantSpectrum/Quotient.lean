/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.RingTheory.Algebra.TensorProduct.RingHom
import ReasLib.Algebra.Amitsur.Complex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.LinearAlgebra.Determinant.Projective
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantBaseChange
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.RingHom.ShiftPower
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.SingletonCover

/-!
# Quotients of affine finite locally free groupoid schemes

This module constructs the invariant spectrum over the base scheme and records its
kernel-pair and fppf quotient properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The descended structure morphism from the invariant spectrum to the base scheme. -/
noncomputable def invariantSpectrumStructureMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (tSharp : A →+* B)
    (eU : Spec (CommRingCat.of A) ≅ G.U.left)
    (h_effective : EffectiveEpi (invariantSpectrumMap G tSharp eU))
    (h_respects : ∀ {T : Scheme.{u}} (f g : T ⟶ G.U.left),
      f ≫ invariantSpectrumMap G tSharp eU =
          g ≫ invariantSpectrumMap G tSharp eU →
        f ≫ G.U.hom = g ≫ G.U.hom) :
    Spec (CommRingCat.of (tSharp.eqLocus (algebraMap A B))) ⟶ S :=
  @EffectiveEpi.desc _ _ _ _ _ (invariantSpectrumMap G tSharp eU)
    h_effective G.U.hom h_respects

/-- The spectrum of the invariant equalizer ring, equipped with its descended morphism to
the base scheme. -/
def invariantSpectrumOver {S : Scheme.{u}} (G : GroupoidScheme S)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (tSharp : A →+* B)
    (eU : Spec (CommRingCat.of A) ≅ G.U.left)
    (h_effective : EffectiveEpi (invariantSpectrumMap G tSharp eU))
    (h_respects : ∀ {T : Scheme.{u}} (f g : T ⟶ G.U.left),
      f ≫ invariantSpectrumMap G tSharp eU =
          g ≫ invariantSpectrumMap G tSharp eU →
        f ≫ G.U.hom = g ≫ G.U.hom) : Over S :=
  Over.mk (invariantSpectrumStructureMap G tSharp eU h_effective h_respects)

section KernelPair

variable {S : Scheme.{u}} (G : GroupoidScheme S)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (tSharp : A →+* B)
  (eU : Spec (CommRingCat.of A) ≅ G.U.left) (eR : Spec (CommRingCat.of B) ≅ G.R.left)
  (h_source : eR.hom ≫ G.s.left =
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ eU.hom)
  (h_target : eR.hom ≫ G.t.left = Spec.map (CommRingCat.ofHom tSharp) ≫ eU.hom)
  [IsFiniteLocallyFree G.s.left] [IsFiniteLocallyFree G.t.left]
  [IsEquivalenceRelation G.t G.s]

end KernelPair

section InvariantSpectrum

variable {S : Scheme.{u}} (G : GroupoidScheme S)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (tSharp : A →+* B)
  (eU : Spec (CommRingCat.of A) ≅ G.U.left) (eR : Spec (CommRingCat.of B) ≅ G.R.left)
  (h_source : eR.hom ≫ G.s.left =
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ eU.hom)
  (h_target : eR.hom ≫ G.t.left = Spec.map (CommRingCat.ofHom tSharp) ≫ eU.hom)
  [IsFiniteLocallyFree G.s.left] [IsFiniteLocallyFree G.t.left]
  [IsEquivalenceRelation G.t G.s]

-- Local instance justification (search instability): the fppf over-topology's
-- subcanonical structure must be passed explicitly to sheaf Yoneda constructions.

end InvariantSpectrum

end AlgebraicGeometry.GroupoidScheme
