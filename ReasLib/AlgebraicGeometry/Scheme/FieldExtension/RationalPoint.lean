/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point


/-!
# Rational points and field extension

This module re-exports rational points of schemes over a field and the pullback
functor on schemes over field spectra. The functor for a field extension `L/K`
takes a scheme over `Spec K` to its base change over `Spec L`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension

end AlgebraicGeometry.FieldExtension
