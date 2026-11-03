/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.QuasiAffine.Descent
import StacksCheckRecall

/-!
# Lemma 31.17.10

Descent of quasi-affineness along standard classes of finite surjections.

@stack 0BD5
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 31.17.10: the target of a finite locally free surjection from a quasi-affine scheme is
quasi-affine. -/

/- The integral-normal branch: the target of a finite surjection from a quasi-affine scheme is
quasi-affine when the target is integral and normal. -/

