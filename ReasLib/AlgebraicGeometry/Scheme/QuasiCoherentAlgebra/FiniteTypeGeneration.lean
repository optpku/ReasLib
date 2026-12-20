/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FinitePresentation

/-!
# Finite-type quasi-coherent subalgebras

For a scheme `S`, `finiteTypeProperty` asks for an epimorphism from a
finitely presentable object in the category of sheaves of commutative
`𝒪_S`-algebras. For a quasi-coherent algebra sheaf `A`, this module singles
out the subobjects of `A` whose carrier algebras are quasi-coherent and
satisfy that finite-type condition.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- An algebra sheaf is of finite type if it is the target of an epimorphism from a finitely
presentable algebra sheaf. -/
def finiteTypeProperty (S : Scheme.{u}) :
    ObjectProperty (Under (schemeCommRingSheaf S)) :=
  fun B ↦ ∃ P : Under (schemeCommRingSheaf S),
    IsFinitelyPresentable.{u} P ∧ ∃ π : P ⟶ B, Epi π

/-- The subalgebras of a quasi-coherent algebra sheaf whose carrier algebras are
quasi-coherent and of finite type. -/
def finiteTypeQuasiCoherentSubalgebras {S : Scheme.{u}} (A : S.QcAlgebraUnder) :
    Set (Subobject A.obj) :=
  { B | qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
      finiteTypeProperty S (B : Under (schemeCommRingSheaf S)) }

/-- A subalgebra belongs to `finiteTypeQuasiCoherentSubalgebras A` exactly when its carrier
algebra is quasi-coherent and of finite type. -/
@[simp] theorem mem_finiteTypeQuasiCoherentSubalgebras
    {S : Scheme.{u}} (A : S.QcAlgebraUnder) (B : Subobject A.obj) :
    B ∈ finiteTypeQuasiCoherentSubalgebras A ↔
      qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
        finiteTypeProperty S (B : Under (schemeCommRingSheaf S)) :=
  Iff.rfl

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
