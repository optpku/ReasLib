/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineSpace.Immersion
import StacksCheckRecall

/-!
# Failure of embedding into affine space without local separatedness

Lemma 70.13.1 needs both quasi-separatedness and local separatedness of the
target. Dropping local separatedness already fails for quasi-separated targets;
whether local separatedness alone suffices is open.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Remark 70.13.2: Dropping local separatedness gives a counterexample even
with a quasi-separated target. Whether local separatedness suffices without
quasi-separatedness remains an open question. -/

