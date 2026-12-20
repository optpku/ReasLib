/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.RationalMap.ComponentStalk
public import ReasLib.AlgebraicGeometry.Scheme.Variety.RationalMap
public import ReasLib.FieldTheory.Extension.Category

/-!
# Function fields of varieties and finitely generated extensions

This file relates varieties with dominant rational maps to finitely generated
field extensions through the function-field construction.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/- The function field carrier and the carrier of its bundled `CommAlgCat` object
   have the same ring operations; this identity equivalence transfers the field
   predicate to the bundled ring instance. -/
theorem functionFieldCommAlg_isField (X : SchemeOverField k) [Variety X] :
    IsField (↑(functionFieldCommAlg X)) := by
  let e : (↑(functionFieldCommAlg X)) ≃+* X.left.functionField :=
    { toFun := id
      invFun := id
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_mul' := by intro x y; rfl
      map_add' := by intro x y; rfl }
  exact e.toMulEquiv.isField (Field.toIsField _)

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry.VarietyDominantRationalMapCat

variable {k : Type u} [Field k]

/- The closed point of the source function-field spectrum is sent to the generic point. -/

/- The map on a rational map is the corresponding pullback on function fields. -/

/- The contravariant function-field functor on varieties and dominant rational maps. -/

/- The affine-model construction proves essential surjectivity and full faithfulness. -/

/-- The affine scheme over `k` obtained from the finite-type subalgebra selected inside a
finitely generated field extension. -/
noncomputable def affineModel (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k) :
    SchemeOverField k :=
  let A : Subalgebra k K.obj :=
    @Algebra.EssFiniteType.subalgebra k K.obj _ _ _ K.property.2
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

end AlgebraicGeometry.VarietyDominantRationalMapCat
