/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.AffinePlane
public import ReasLib.AlgebraicGeometry.QuadricCone.Punctured
import StacksCheckRecall

/-!
# Invertible sheaves on the affine plane and the punctured quadratic cone
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open CategoryTheory.MonoidalCategory
open Scheme.Modules

universe u

/- Exercise 111.40.6 (1): every invertible sheaf on two-dimensional affine space
over a field is trivial. -/

/- Exercise 111.40.6 (2): every invertible sheaf on any open subscheme of
two-dimensional affine space over a field is trivial. -/

-- Every invertible sheaf on an open subscheme extends to the affine plane.

-- The affine plane is the spectrum of the polynomial ring in two variables.
#check (AlgebraicGeometry.affineSpaceTwo_specIso :
  ∀ (k : Type u) [Field k],
    AffineSpaceOverField k 2 ≅ Spec (CommRingCat.of (MvPolynomial (Fin 2) k)))

/- Exercise 111.40.6 (3): the punctured affine quadratic cone over a field admits
a nontrivial invertible sheaf. -/

