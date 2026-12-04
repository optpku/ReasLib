/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.LocalRing.Nodal.TangentCone

/-!
# Nodal local rings in algebraic geometry

This module brings together scheme normalization, projective spectra, fibres,
and local algebra for schemes over a field. It also re-exports results on
local-ring completions, normal Nagata rings, and the quadratic description
of the tangent cone of a nodal local ring.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

namespace NodalLocalRing

end NodalLocalRing
