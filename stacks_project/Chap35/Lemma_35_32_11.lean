/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus.Smooth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 35.32.11: in a commutative square of schemes, source-locus membership
is preserved and reflected when the target map is smooth at the marked image
and the canonical comparison to the pullback is étale at the marked point. -/

