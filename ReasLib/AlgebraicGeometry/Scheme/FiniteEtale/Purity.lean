/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity
public import ReasLib.RingTheory.Depth
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Purity for finite étale covers of punctured spectra

This module re-exports the purity condition for a local ring. It says that
every finite étale cover of the punctured spectrum is isomorphic to the
restriction of a finite étale cover of the whole spectrum. The imports also
provide module depth, scheme fibers, smooth morphisms, and locally
Noetherian schemes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
