/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Function-field maps of scheme morphisms

This leaf owns the map on function fields induced by a morphism of integral
schemes once its action on generic points has been specified.  The generic-point
equality is explicit because an arbitrary scheme morphism need not be dominant.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The map on function fields induced by a morphism of integral schemes that sends the generic
point of its source to the generic point of its target. -/
noncomputable def functionFieldMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    (h_generic : f (genericPoint X) = genericPoint Y) :
    Y.functionField →+* X.functionField :=
  ((Y.presheaf.stalkCongr (.of_eq h_generic.symm)).hom ≫
    f.stalkMap (genericPoint X)).hom

/-- The algebra structure on the source function field induced by a generic-point preserving
morphism of integral schemes. -/
@[reducible]
noncomputable def functionFieldAlgebra
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    (h_generic : f (genericPoint X) = genericPoint Y) :
    Algebra Y.functionField X.functionField :=
  (f.functionFieldMap h_generic).toAlgebra

/-- The transcendence degree of the source function field over the target function field,
computed using the algebra structure induced by a generic-point preserving morphism. -/
noncomputable def functionFieldTrdeg
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    (h_generic : f (genericPoint X) = genericPoint Y) : ℕ :=
  -- Local instance justification (instance diamond): distinct morphisms can induce competing algebra structures on the same pair of function fields.
  letI : Algebra Y.functionField X.functionField := f.functionFieldAlgebra h_generic
  Cardinal.toNat (Algebra.trdeg Y.functionField X.functionField)

end AlgebraicGeometry.Scheme.Hom
