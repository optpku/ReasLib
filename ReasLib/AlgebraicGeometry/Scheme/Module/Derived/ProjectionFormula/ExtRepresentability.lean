/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.Ext
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Noetherian

/-!
# Ext comparisons over a Noetherian base

This module re-exports degreewise cohomology comparisons on quasi-coherent
coefficients, including compatibility with the connecting maps of short
exact sequences, and the Noetherian pseudo-coherence interface. It sets up
a locally finite type morphism to a Noetherian base, a bounded-above
derived module with coherent cohomology, and a bounded complex of coherent
sheaves whose cohomology has proper support over the base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory DerivedCategory.TStructure
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace ProjectionFormula

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [hS_noetherian : IsNoetherian S] [hf_finiteType : LocallyOfFiniteType f]
variable (E : DerivedCategory.CohomologyIn
  (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
variable (hE_boundedAbove :
  (t.minus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) E.obj)
variable (hE_coherent : DerivedCategory.cohomologyIn
  (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf) E.obj)
variable (G : CochainComplex X.Modules ℤ)
variable (hG_bounded : CochainComplex.bounded X.Modules G)
variable [hG_coherent : ∀ i : ℤ, (G.X i).IsCoherent]

variable [hG_properSupport : ∀ i : ℤ, Scheme.Modules.HasProperSupportOver f
  (RingedSpace.ModuleDerived.cohomologySheaf (DerivedCategory.Q.obj G) i)]

include hS_noetherian hf_finiteType hE_boundedAbove hE_coherent hG_bounded
  hG_coherent hG_properSupport

end ProjectionFormula
end ModuleDerived
end Scheme
end AlgebraicGeometry
