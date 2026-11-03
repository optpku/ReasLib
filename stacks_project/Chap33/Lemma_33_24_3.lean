/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Product
import StacksCheckRecall

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.24.3: for quasi-compact morphisms of schemes over a field, the product of their
canonical scheme-theoretic-image factorizations is a scheme-theoretic-image factorization of the
product morphism. -/

