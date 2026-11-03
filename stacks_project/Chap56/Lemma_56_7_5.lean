/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FourierMukai

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 56.7.5: over a field, for finite-type schemes with separated source,
coherent kernels flat over the source with support finite over the target
classify exact linear functors on coherent modules via Fourier--Mukai restriction. -/

