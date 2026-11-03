/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Remark 56.7.3: if `X` and `Y` are schemes over the common affine base
`Spec (CommRingCat.of R)` and an equivalence `F` of their coherent-module
categories is `R`-linear, then its pullback-and-tensor description can be
chosen with the scheme isomorphism defined over that base. -/

