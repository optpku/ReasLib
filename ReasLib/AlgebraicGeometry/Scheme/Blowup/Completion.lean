/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.BaseChange

/-!
# Blowups and punctured spectra of local rings

This module re-exports local-ring adic completion and flat base change of
blowups. It also includes the punctured spectrum of a local ring as the open
subscheme obtained by removing the closed point from its spectrum.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry IsLocalRing

universe u

namespace AlgebraicGeometry.IsAdmissibleBlowup

end AlgebraicGeometry.IsAdmissibleBlowup
