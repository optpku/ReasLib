/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Jacobson
public import ReasLib.RingTheory.Jacobson.Cardinality

/-!
# Jacobson schemes after large field extensions

This file records cardinality bounds that ensure algebraicity of residue fields at closed points
and the Jacobson property after extending the base field of a scheme.
-/

@[expose] public section

open Cardinal
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FieldExtension

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

end AlgebraicGeometry.FieldExtension
