/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Punctured strict henselizations

This module collects the punctured spectrum construction, which removes the closed point
from the spectrum of a local ring, and the theory of strict henselizations of local rings.
It also reexports scheme stalks and open immersions for working with these spectra at points
of a scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.PuncturedSpectrum

universe u v

namespace AlgebraicGeometry.Scheme.PuncturedStrictHenselization

end AlgebraicGeometry.Scheme.PuncturedStrictHenselization
