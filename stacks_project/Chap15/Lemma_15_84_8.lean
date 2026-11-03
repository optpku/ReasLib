/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Perfect.Nilpotent
import StacksCheckRecall

@[expose] public section

/-!
@stack 0DJG

# Lemma 15.84.8 (Stacks `0DJG`)

Let `R' → A'` be flat and of finite presentation, let `R' → R` be surjective with
nilpotent kernel, and put `A = A' ⊗[R'] R`.  If the derived tensor base change of
`K' : D(A')` to `D(A)` is perfect relative to `R`, then `K'` is perfect relative to `R'`.

The reusable owner uses the explicit left tensor-factor homomorphism and also exposes the
symmetric iff.  Pseudo-coherence and finite Tor-dimension reflection are kept as independent
property-level APIs.  This source facade has no dependency on a Chapter 15.67 theorem and does
not rebuild a projective-model comparison.
-/

open CategoryTheory

open scoped TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

/- Lemma 15.84.8, Stacks `0DJG`: relative perfectness descends across the stated surjective
nilpotent tensor base change. -/

/- The symmetric reusable form combines the source direction with ordinary flat base change. -/

/- The explicit derived tensor base-change object used in both statements. -/

/- The independent pseudo-coherence reflection used by the owner. -/

/- The independent finite Tor-dimension reflection used by the owner. -/

end
