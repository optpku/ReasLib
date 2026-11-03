/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.LeftDerived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction

/-! # Compatibility for admissible fibre complexes with chart parameters -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Complexes

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical induced map on fibres of a morphism of test schemes. -/
abbrev fiberMap (f : X ⟶ B) {σ τ : SchemeOver B} (h : σ ⟶ τ) :
    pullback f σ.hom ⟶ pullback f τ.hom := CohStack.fiberMap f h

/-- The identity test-scheme morphism induces the identity fibre map. -/
theorem fiberMap_id_eq (f : X ⟶ B) (σ : SchemeOver B) :
    fiberMap f (𝟙 σ) = 𝟙 (pullback f σ.hom) := CohStack.fiberMap_id_eq f σ

/-- The fibre map of a composite is the composite of the induced fibre maps. -/
theorem fiberMap_comp_eq (f : X ⟶ B) {σ τ ρ : SchemeOver B}
    (h : σ ⟶ τ) (k : τ ⟶ ρ) :
    fiberMap f (h ≫ k) = fiberMap f h ≫ fiberMap f k := CohStack.fiberMap_comp_eq f h k

end AlgebraicGeometry.AlgebraicSpace.Complexes
