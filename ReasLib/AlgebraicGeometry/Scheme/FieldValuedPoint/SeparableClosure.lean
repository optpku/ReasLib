/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Separable closures at field-valued points

A field-valued point makes its source field an algebra over the residue field at its
image. For an algebraically closed source field, `separableClosureOfAlgClosed` gives
the intermediate field of elements separable over that residue field. It realizes a
separable closure of the residue field inside the source field.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FieldValuedPoint

variable {X : Scheme.{u}}

/-- The algebra structure on a source field induced by the residue-field map at its image. -/
noncomputable instance residueFieldAlgebra (p : FieldValuedPoint X) :
    Algebra (X.residueField p.image) p.K :=
  p.residueFieldHom.hom.toAlgebra

/-- The separable closure of the image residue field inside an algebraically closed source field. -/
noncomputable def separableClosureOfAlgClosed (p : FieldValuedPoint X)
    (isAlgClosed : IsAlgClosed p.K) : IntermediateField (X.residueField p.image) p.K :=
  _root_.separableClosure (X.residueField p.image) p.K

end AlgebraicGeometry.Scheme.FieldValuedPoint
