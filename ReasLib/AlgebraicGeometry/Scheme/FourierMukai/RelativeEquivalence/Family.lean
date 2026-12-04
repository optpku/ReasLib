/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.RelativeEquivalence

/-!
# Imports for families of relative Fourier–Mukai equivalences

This module brings together relative Fourier–Mukai kernels, schemes over a base,
and morphisms of finite type. It also re-exports the field spectrum as the
terminal scheme over that field, which serves as the source of rational points
of a base over the field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace FourierMukaiObject.RelativeEquivalenceFamily

end FourierMukaiObject.RelativeEquivalenceFamily
