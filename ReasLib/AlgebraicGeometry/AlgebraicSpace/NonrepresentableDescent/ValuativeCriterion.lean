/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# The valuative test for the nonrepresentable descent example

For a field `k`, the inclusion `k[X] → k⟦X⟧` makes the spectrum of the power
series ring a scheme over the affine line. The inclusion into the Laurent series
field gives the map from its generic point, also over the affine line. This
module defines these maps for the valuative test and records their underlying
spectrum maps. It also defines the map from the origin of the covering affine
line to the cover over the base, using evaluation at zero.
-/

public section

open CategoryTheory Limits Opposite
open scoped PowerSeries LaurentSeries

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

/-- The spectrum map induced by the inclusion of polynomials into power series. -/
@[expose] def powerSeriesHom (k : Type u) [Field k] :
    Spec (CommRingCat.of (PowerSeries k)) ⟶ base k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (PowerSeries k)))

/-- The power-series spectrum over the affine line via the polynomial inclusion. -/
@[expose] def powerSeriesOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk (powerSeriesHom k)

/-- The structure map of the power-series spectrum is induced by the polynomial inclusion. -/
theorem powerSeriesOver_hom (k : Type u) [Field k] :
    (powerSeriesOver k).hom = powerSeriesHom k := rfl

/-- The map from the power-series spectrum to the base in the category over the affine line. -/
@[expose] def powerSeriesToBase (k : Type u) [Field k] : powerSeriesOver k ⟶ baseAsOver k :=
  toBaseAsOver k (powerSeriesOver k)

/-- The spectrum map induced by the inclusion of power series into Laurent series. -/
@[expose] def verticalHom (k : Type u) [Field k] :
    Spec (CommRingCat.of (LaurentSeries k)) ⟶ Spec (CommRingCat.of (PowerSeries k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k)))

/-- The Laurent-series spectrum over the affine line through the power-series spectrum. -/
@[expose] def laurentOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk (verticalHom k ≫ (powerSeriesOver k).hom)

/-- The structure map of the Laurent-series spectrum factors through the power-series spectrum. -/
theorem laurentOver_hom (k : Type u) [Field k] :
    (laurentOver k).hom = verticalHom k ≫ (powerSeriesOver k).hom := rfl

/-- The inclusion of power series into Laurent series induces a morphism over the affine line. -/
@[expose] def vertical (k : Type u) [Field k] : laurentOver k ⟶ powerSeriesOver k :=
  Over.homMk (verticalHom k) rfl

/-- The underlying arrow of the Laurent-series to power-series map is the spectrum inclusion. -/
theorem vertical_left (k : Type u) [Field k] :
    (vertical k).left = verticalHom k := rfl

/-- The origin of the covering affine line as a morphism over the base. -/
@[expose] def originToCover (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    originOver k k' ⟶ cover k k' :=
  Over.homMk (originHom k k') rfl

/-- The underlying arrow of the relative origin map is evaluation at zero on spectra. -/
theorem originToCover_left (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (originToCover k k').left = originHom k k' := rfl

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
