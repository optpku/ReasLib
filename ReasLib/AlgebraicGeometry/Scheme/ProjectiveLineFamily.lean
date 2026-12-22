/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Divisor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension

/-!
# Families in the relative projective line

For a scheme `X` over `S`, a family is given by ideal sheaf data defining a
closed subscheme `W` of `X ×ₛ ℙ¹ₛ`. The zero and infinity fibers are cut out
on `W` by pulling back the corresponding divisor ideals from the relative
projective line. The module defines their projections to `X` and takes the
kernels of those morphisms to obtain the ideal sheaf data of their
scheme-theoretic images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The relative product `X ×ₛ ℙ¹ₛ` in which a projective-line family lives. -/
abbrev space {S : Scheme.{u}} (X : Over S) : Scheme.{u} :=
  pullback X.hom (ProjectiveSpace.toBase 1 S)

/-- The inverse image on `W` of the zero divisor of the relative projective line. -/
noncomputable def zeroDivisor {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : W.subscheme.IdealSheafData :=
  (ProjectiveLine.Relative.zeroDivisor S).comap
    (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The inverse image on `W` of the infinity divisor of the relative projective line. -/
noncomputable def infinityDivisor {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : W.subscheme.IdealSheafData :=
  (ProjectiveLine.Relative.infinityDivisor S).comap
    (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The composite morphism from the zero fiber of `W` to `X`. -/
noncomputable def zeroToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : (zeroDivisor X W).subscheme ⟶ X.left :=
  (zeroDivisor X W).subschemeι ≫ W.subschemeι ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The composite morphism from the infinity fiber of `W` to `X`. -/
noncomputable def infinityToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : (infinityDivisor X W).subscheme ⟶ X.left :=
  (infinityDivisor X W).subschemeι ≫ W.subschemeι ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The zero fiber viewed by its scheme-theoretic image as a closed subscheme of `X`. -/
noncomputable def zeroImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : X.left.IdealSheafData :=
  (zeroToX X W).ker

/-- The infinity fiber viewed by its scheme-theoretic image as a closed subscheme of `X`. -/
noncomputable def infinityImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : X.left.IdealSheafData :=
  (infinityToX X W).ker

end AlgebraicGeometry.ProjectiveLineFamily
