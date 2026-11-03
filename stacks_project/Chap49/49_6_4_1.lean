/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing

@[expose] public section

open AlgebraicGeometry

universe u v

/- 49.6.4.1: for a quasi-finite homomorphism `A → B` of Noetherian rings and a
chosen finite model `A → B' → B` inducing an open immersion on spectra, there is
a canonical `B`-bilinear pairing `ω_{B/A} × J → B`, where `J` is the annihilator
of the diagonal ideal. -/

