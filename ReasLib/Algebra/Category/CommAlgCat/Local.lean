/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.LocalCategory

/-!
# Local algebras and local algebra maps

This module defines the category of local algebras over a fixed commutative ring, with local
algebra homomorphisms as its arrows.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace LocalAlgCat

variable (A : Type u) [CommRing A]

namespace Hom

end Hom

end LocalAlgCat
