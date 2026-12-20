/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenImmersion

/-!
# Finite-type quasi-coherent subobjects

For a module sheaf on a scheme, `finiteTypeQuasiCoherentSubobjects` collects
the subobjects whose underlying module sheaves are quasi-coherent and locally
finitely generated. The membership lemma tests these two conditions directly.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The quasi-coherent subobjects of a scheme module that are of finite type. -/
def finiteTypeQuasiCoherentSubobjects (F : X.Modules) : Set (Subobject F) :=
  { G | ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsFiniteType }

/-- A subobject belongs to `finiteTypeQuasiCoherentSubobjects F` exactly when its underlying
module is quasi-coherent and of finite type. -/
@[simp] theorem mem_finiteTypeQuasiCoherentSubobjects
    (F : X.Modules) (G : Subobject F) :
    G ∈ finiteTypeQuasiCoherentSubobjects F ↔
      ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsFiniteType :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Modules

end
