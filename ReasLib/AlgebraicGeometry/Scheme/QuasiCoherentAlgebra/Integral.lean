/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FiniteTypeGeneration
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Finite
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Sections
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral quasi-coherent algebra sheaves

This file defines integrality of quasi-coherent algebra sheaves and states their approximation by
finite quasi-coherent algebra sheaves.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- A quasi-coherent algebra sheaf is integral if its structure map on every affine open is an
integral ring homomorphism. -/
def IsIntegral {S : Scheme.{u}} (A : S.QcAlgebraUnder) : Prop :=
  ∀ (U : S.Opens), IsAffineOpen U → (qcAlgebraStructureMap A U).hom.IsIntegral

/-- The subalgebras of a quasi-coherent algebra sheaf whose carrier algebras are
quasi-coherent and finite over the structure sheaf. -/
def finiteQuasiCoherentSubalgebras {S : Scheme.{u}} (A : S.QcAlgebraUnder) :
    Set (Subobject A.obj) :=
  { B | qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
      finiteProperty S (B : Under (schemeCommRingSheaf S)) }

/-- A subalgebra belongs to `finiteQuasiCoherentSubalgebras A` exactly when its carrier algebra
is quasi-coherent and finite over the structure sheaf. -/
@[simp] theorem mem_finiteQuasiCoherentSubalgebras
    {S : Scheme.{u}} (A : S.QcAlgebraUnder) (B : Subobject A.obj) :
    B ∈ finiteQuasiCoherentSubalgebras A ↔
      qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
        finiteProperty S (B : Under (schemeCommRingSheaf S)) :=
  Iff.rfl

namespace IsIntegral

end IsIntegral

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
