/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport.Pullback
import StacksCheckRecall

/-!
# Flat inverse images of scheme-theoretic supports

The inverse image of a scheme-theoretic support of a finite-type quasi-coherent
module along a flat morphism of algebraic spaces is again a scheme-theoretic
support.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

open AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 67.30.10: The inverse image of a scheme-theoretic support of a
finite-type quasi-coherent module along a flat morphism of algebraic spaces
is the scheme-theoretic support of its pullback. -/

