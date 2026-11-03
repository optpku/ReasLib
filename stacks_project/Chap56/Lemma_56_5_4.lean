/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.BaseChange

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

/- Lemma 56.5.4 (1): affine pushforward on the first factor pulls back the
kernel along the corresponding fiber-product morphism. -/

/- Lemma 56.5.4 (2): flat pullback on the second factor pulls back the kernel
along the corresponding fiber-product morphism. -/

/- Lemma 56.5.4 (3): restriction along an open immersion on the second factor
pulls back the kernel along the corresponding fiber-product morphism. -/

