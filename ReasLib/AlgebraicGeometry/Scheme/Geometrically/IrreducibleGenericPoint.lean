/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure

/-!
# Generic-point criteria for geometric irreducibility

This leaf relates geometric irreducibility of an irreducible scheme over a
field to the residue field at a chosen generic point.  The induced field
algebra is the canonical `Scheme.Hom.ResidueField.algebraOfSpec` owner.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GeometricallyIrreducible.GenericPoint

section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

namespace ResidueField

end ResidueField

end

end GeometricallyIrreducible.GenericPoint

end AlgebraicGeometry
