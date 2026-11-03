/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Associated
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 28.28.3: for an ample invertible module `L` and its section-ring projective
morphism `f`, the associated sheaf of the full integer-graded twisted-section module pulls
back naturally to every quasicoherent module, and the induced degree-zero global-sections
composite is the canonical zeroth-twist identification. -/

