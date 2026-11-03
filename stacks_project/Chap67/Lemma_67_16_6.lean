/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 67.16.6: Let `S` be a scheme. A commutative square of algebraic spaces
over `S` induces a morphism between the scheme-theoretic images of the
horizontal maps, filling the two squares `X₁ ⟶ Z₁ ⟶ Y₁` over `X₂ ⟶ Z₂ ⟶ Y₂`. -/

