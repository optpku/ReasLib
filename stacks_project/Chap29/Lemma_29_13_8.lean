/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Operations
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 29.13.8: a morphism over a base from a quasi-affine morphism to a
quasi-separated morphism is quasi-affine. -/

/- In particular, every morphism from a quasi-affine scheme to a
quasi-separated scheme is quasi-affine. -/

