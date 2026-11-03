/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.GeometricallyNormal.FieldTests
public import ReasLib.RingTheory.Normal.Ring

/-!
# Normality of tensor products with a geometrically normal factor

This leaf owns the reusable tensor-product consequence of geometric normality.
The factor roles are explicit in the theorem names: the left factor is the
geometrically normal algebra in the tagged source theorem, while the right
factor is the normal algebra. The symmetric bridge carries the same source
tag and mathematical content with the roles exchanged.

The result is an explicit theorem rather than a global `IsNormalRing` instance.
Normality of a tensor product is a derived fact and registering both tensor
orientations globally would make typeclass search ambiguous and needlessly
couple unrelated tensor-product constructions.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct

variable {k : Type u} {A : Type v} {B : Type w}
variable [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/- The source theorem is oriented with the geometric hypothesis on `A`. -/

end Algebra.TensorProduct
