/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude.Polynomial
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

/- Lemma 47.3.10: If `A` is Noetherian and `E` is an injective `A`-module, then the
polynomial extension `PolynomialModule A E`, canonically representing
`E ⊗[A] Polynomial A`, has injective amplitude `[0, 1]` over `Polynomial A` when placed
in degree zero.
-/

-- The same polynomial extension has finite injective dimension as a module.

