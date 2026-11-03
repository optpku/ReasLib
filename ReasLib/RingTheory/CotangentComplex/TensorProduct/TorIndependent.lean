/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence

/-!
# Tor-independent tensor products and cotangent complexes

For Tor-independent commutative algebras over a common base, the canonical
cotangent comparison for the tensor product is an isomorphism and its cone
vanishes.  The resulting cotangent object is represented by the biproduct of
the two scalar-extended cotangent complexes.
-/

@[expose] public section

open Algebra.CotangentComplex
open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace Algebra.CotangentComplex

end Algebra.CotangentComplex
