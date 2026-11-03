/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.RelativeStrictTransform
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat
open Algebra.TensorProduct
open scoped AffineBlowupChart PrimeSpectrum TensorProduct

noncomputable section

universe u v

/- Lemma 38.30.2: a finite module whose localization away from `f` has rank `r` at every
extended base prime becomes free of rank `r` on a principal neighbourhood of every extended
base prime after a suitable finitely generated blowup. -/

