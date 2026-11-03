/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Projective
public import ReasLib.Geometry.Manifold.Algebra.SmoothFunctions.Flat
import StacksCheckRecall

@[expose] public section

universe u v

open scoped Manifold ContDiff

/- Remark 111.5.4 (1): a finitely presented flat module over a commutative ring is projective. -/

/- Remark 111.5.4 (2): a finite flat non-projective module forces the coefficient ring to be
non-Noetherian. -/

/- Remark 111.5.4 (3): there is a finite flat non-projective module over the ring of `C^∞`
functions on `ℝ`. -/

