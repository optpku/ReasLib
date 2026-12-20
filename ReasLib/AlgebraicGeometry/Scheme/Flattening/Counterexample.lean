/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec

/-!
# A nonrepresentable flattening functor

This module defines a flattening functor over a two-variable polynomial ring whose infinitesimal
fibers are singletons but whose fiber over the power-series completion is empty.
-/

@[expose] public section

open CategoryTheory CategoryTheory.CommRingCat Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
  MvPolynomial

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Flattening.Counterexample

/-- The `k[x, y]`-module obtained from `k[x, x⁻¹, y] / (y)` by restriction of scalars. -/
def module (k : Type u) [Field k] : ModuleCat.{u} (MvPolynomial (Fin 2) k) :=
  let R := MvPolynomial (Fin 2) k
  let L := Localization.Away (MvPolynomial.X (0 : Fin 2) : R)
  let J : Ideal L :=
    Ideal.span ({algebraMap R L (MvPolynomial.X (1 : Fin 2))} : Set L)
  let algebraMapToQuotient : R →+* L ⧸ J :=
    (Ideal.Quotient.mk J).comp (algebraMap R L)
  (ModuleCat.restrictScalars algebraMapToQuotient).obj (ModuleCat.of (L ⧸ J) (L ⧸ J))

end AlgebraicGeometry.Scheme.Flattening.Counterexample
