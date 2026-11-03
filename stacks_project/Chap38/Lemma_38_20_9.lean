/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.InDimensions
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 38.20.9: for a finite-type quasicoherent module over a locally finite-type
morphism, the fibrewise nonflat loci have dimension less than `n` exactly when the module
is flat over the base in dimensions at least `n`. -/

/- The flatness-in-dimensions condition is preserved by arbitrary scheme base change. -/

