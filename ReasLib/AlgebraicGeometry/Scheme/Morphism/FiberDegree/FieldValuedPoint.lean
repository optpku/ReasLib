/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree

/-!
# Fibre-degree bounds at field-valued points

This file relates uniform fibre-degree bounds to pullbacks along field-valued
points and records their pointwise residue degrees.
-/

@[expose] public section

open CategoryTheory Limits
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The canonical scalar action of the source field on the residue field of a point of a
field-valued pullback. -/
noncomputable instance fieldValuedPointPullbackResidueFieldAlgebra
    (f : X ⟶ Y) {k : Type u} [Field k]
    (g : Spec (CommRingCat.of k) ⟶ Y) (x : (pullback f g : Scheme)) :
    Algebra k ((pullback f g : Scheme).residueField x) :=
  ResidueField.algebraOfSpec (pullback.snd f g) x

/-- The degree over the source field of the residue field at a point of a field-valued
pullback. -/
noncomputable abbrev fieldValuedPointPullbackResidueDegree
    (f : X ⟶ Y) {k : Type u} [Field k]
    (g : Spec (CommRingCat.of k) ⟶ Y) (x : (pullback f g : Scheme)) : ℕ :=
  Module.finrank k ((pullback f g : Scheme).residueField x)

end Scheme.Hom
end AlgebraicGeometry
