/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

@[expose] public section

noncomputable section

universe u

/- 56.5.1.1: For a commutative ring `R`, schemes `X` and `Y` over
`Spec (CommRingCat.of R)`, and qcqs `X`, with kernel `K` on `Limits.pullback x y`,
the Fourier--Mukai functor is the composition of
`Scheme.QCoh.pullback (Limits.pullback.fst x y)`, tensoring by `K`, and
`Scheme.QCoh.pushforward (Limits.pullback.snd x y)`. -/

