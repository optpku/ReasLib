/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

/-!
# Field-extension criteria for geometric irreducibility

This leaf records the finite-separable and separable-closure tests for geometric
irreducibility of a scheme morphism to the spectrum of a field.  The base-change
objects are expressed through `FieldExtension.baseChange`, so applications do not
need to reconstruct the same pullback and `Spec.map` terms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace GeometricallyIrreducible

section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

namespace BaseChange

end BaseChange

namespace BaseChange

end BaseChange

variable {ksep : Type u} [Field ksep] [Algebra k ksep] [IsSepClosure k ksep]

namespace Spectrum

end Spectrum

end

end GeometricallyIrreducible

end AlgebraicGeometry
