/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries.Morphism
public import ReasLib.AlgebraicGeometry.Curve.GenericallyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Twist

/-!
# Linear series and inseparability in characteristic p

This module brings together the setting for maps from curves to projective
space, the theory of étale morphisms, and separability of field extensions.
It also re-exports the setting for Frobenius twists, which are formed by
base change along iterates of absolute Frobenius on the base scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSeries

end AlgebraicGeometry.LinearSeries
