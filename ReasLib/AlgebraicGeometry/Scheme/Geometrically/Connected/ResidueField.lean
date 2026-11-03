/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible

/-!
# Residue-field criteria for geometric connectedness

The canonical residue-field algebra induced by a structure morphism to
`Spec k` gives pointwise criteria for geometric connectedness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace GeometricallyConnected.ResidueField

section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

end

end GeometricallyConnected.ResidueField

end AlgebraicGeometry
