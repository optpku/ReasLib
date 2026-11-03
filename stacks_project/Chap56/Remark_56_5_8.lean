/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.AffineOpen

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

/- Remark 56.5.8: for a quasi-compact scheme with affine diagonal, quasicoherent kernels
correspond to relatively linear, coproduct-preserving functors that are right exact after
affine-open pushforward and preserve initial exactness of stalkwise split short exact sequences. -/

