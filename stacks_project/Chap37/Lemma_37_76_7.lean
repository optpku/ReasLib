/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.FinitePresentation.UniversalIdempotent
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct

universe u v w

/- Lemma 37.76.7: a finite, finitely presented `A`-algebra `B` admits a finitely
presented `A`-algebra carrying an idempotent that maps to every idempotent after
arbitrary base change. -/

