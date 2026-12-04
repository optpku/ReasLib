/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.KernelCategory

/-!
# Imports for relative Fourier–Mukai equivalences

This module re-exports the relative kernel category imports, including smooth
proper schemes over a fixed base and the triple fiber product used to convolve
kernels. It makes the projections from that product available for the
pullback and pushforward in convolution.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

