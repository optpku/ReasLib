/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Factorization

/-!
# Finite morphisms and scheme pullbacks

This module re-exports Mathlib's theory of finite morphisms, including stability under base
change, and the properties of the underlying maps of scheme morphisms. It also re-exports the
construction of scheme fiber products by gluing, using tensor products in the affine case.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.IsFinite

end AlgebraicGeometry.IsFinite
