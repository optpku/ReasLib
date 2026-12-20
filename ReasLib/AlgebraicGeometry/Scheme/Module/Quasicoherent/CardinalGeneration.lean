/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Cardinal-bounded quasi-coherent subobjects

For a module sheaf `ℱ` on a scheme and a cardinal `κ`,
`kappaGeneratedQuasiCoherentSubobjects κ ℱ` is the set of subobjects of
`ℱ` whose underlying sheaves are quasi-coherent and admit local generating
families of cardinality at most `κ` on each chart. The membership lemma
expresses these two conditions as a conjunction.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The quasi-coherent subobjects of `ℱ` that are `κ`-generated. -/
def kappaGeneratedQuasiCoherentSubobjects
    (κ : Cardinal.{u}) (ℱ : X.Modules) : Set (Subobject ℱ) :=
  { G | ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsKappaGenerated κ }

/-- A subobject belongs to `kappaGeneratedQuasiCoherentSubobjects κ ℱ` exactly when its
underlying module is quasi-coherent and `κ`-generated. -/
@[simp] theorem mem_kappaGeneratedQuasiCoherentSubobjects
    (κ : Cardinal.{u}) (ℱ : X.Modules) (G : Subobject ℱ) :
    G ∈ kappaGeneratedQuasiCoherentSubobjects κ ℱ ↔
      ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsKappaGenerated κ :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Modules

end
