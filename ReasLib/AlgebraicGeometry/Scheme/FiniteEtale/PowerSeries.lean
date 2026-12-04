/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.RingTheory.Depth

/-!
# Imports for finite étale covers and formal power series

The exports combine multivariate formal power series and their inversion theory
with scheme pullbacks, finite étale covers, and module depth. They include the
punctured spectrum of a local ring, obtained by removing its closed point, and
the purity condition that every finite étale cover of the punctured spectrum
extends to the whole spectrum up to isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
