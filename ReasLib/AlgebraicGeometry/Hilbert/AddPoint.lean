/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import ReasLib.AlgebraicGeometry.Hilbert.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.CategoryTheory.RepresentablePresheaf

/-!
# Adding a point to a relative effective divisor

This file constructs addition of Hilbert points, the natural transformation that adds the
graph of a section, and the induced morphism between explicit representing objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Hilbert

variable {S : Scheme.{u}}

/-- The graph of a morphism `x : T ⟶ X` over `S` inside `X ×ₛ T`. -/
def sectionGraph {X T : Over S} (x : T ⟶ X) :
    T.left ⟶ pullback X.hom T.hom :=
  pullback.lift x.left (𝟙 T.left) (x.w.trans (Category.id_comp _).symm)

/-- The ideal sheaf defining the graph of a morphism `x : T ⟶ X` over `S`. -/
def sectionIdeal {X T : Over S} (x : T ⟶ X) :
    (pullback X.hom T.hom).IdealSheafData :=
  (sectionGraph x).ker

namespace Point

end Point

end AlgebraicGeometry.Hilbert
