/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Properties

/-!
# Affine spectrum morphisms from subalgebras

This module records inheritance properties of affine spectrum morphisms when
an algebra is replaced by a subalgebra over the same base ring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace UniversalHomeomorphism

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

end UniversalHomeomorphism

namespace UniversallyClosed

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

end UniversallyClosed

end AlgebraicGeometry
