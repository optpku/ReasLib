/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.MatlisApproximation
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

/- Lemma 52.20.3: the local-cohomology system admits an eventual compatible
   approximation by a Matlis dual with finite-length cokernels and kernel
   transition images. Ordinary module cohomology uses the nonnegative-degree
   convention `i : ℕ`, with `(i : ℤ) ≤ s`. -/

