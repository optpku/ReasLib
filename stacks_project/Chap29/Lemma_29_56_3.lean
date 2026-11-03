/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Factorization
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 29.56.3: a quasi-finite morphism between affine schemes factors through an affine scheme
as an open immersion followed by a finite morphism. -/

