/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.PicardGroup
public import ReasLib.AlgebraicGeometry.QuasiSection.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.FieldTheory.PrimeField.PowerCriterion
public import ReasLib.RingTheory.Excellent
public import Mathlib.RingTheory.DedekindDomain.Different
public import ReasLib.RingTheory.Normal.Nagata

/-!
# Ring conditions for quasi-sections over Dedekind bases

This module defines two ring-theoretic conditions for studying quasi-sections.
`ResidueFieldsPrimeAlgebraic` requires each maximal residue field to be algebraic over
its prime field. For a domain, `FiniteIntegralClosurePicTorsion` requires the Picard
group of its integral closure in each finite extension of its fraction field to be torsion.
-/

@[expose] public section

universe u

open CategoryTheory CommRingCat

noncomputable section

namespace AlgebraicGeometry

/-- Residue fields of `A` at maximal ideals are algebraic over a finite field. -/
class ResidueFieldsPrimeAlgebraic (A : Type u) [CommRing A] : Prop where
  /-- Every maximal residue field is algebraic over its prime field. -/
  isPrimeAlgebraic_residueField :
    ∀ (m : Ideal A) [m.IsMaximal], FieldExtension.IsPrimeAlgebraic m.ResidueField

/-- Picard groups of finite integral closures of `A` are torsion groups. -/
class FiniteIntegralClosurePicTorsion (A : Type u) [CommRing A] [IsDomain A] : Prop where
  /-- If `L` is a finite extension of `FractionRing A`, then
  `CommRing.Pic (integralClosure A L)` is torsion. -/
  pic_torsion :
    ∀ (L : Type u) [Field L] [Algebra A L] [Algebra (FractionRing A) L]
      [IsScalarTower A (FractionRing A) L] [FiniteDimensional (FractionRing A) L],
      IsMulTorsion (CommRing.Pic (integralClosure A L))

end AlgebraicGeometry
