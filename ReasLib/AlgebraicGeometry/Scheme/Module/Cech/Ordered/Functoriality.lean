/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Ordered

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleCech.Ordered

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- A module morphism induces a morphism on an ordered Čech summand. -/
noncomputable def summandMap (𝒰 : ι → X.Opens) {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (p : ℕ) (σ : OrderedCechIndex ι p) :
    summand 𝒰 ℱ p σ ⟶ summand 𝒰 𝒢 p σ :=
  AlgebraicGeometry.Scheme.openCoverModuleCechSummandMap 𝒰 φ p σ.toFun

/-- The diagonal finite-biproduct map induced on an ordered Čech term. -/
noncomputable def termMap (𝒰 : ι → X.Opens) {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (p : ℕ) : term 𝒰 ℱ p ⟶ term 𝒰 𝒢 p :=
  biproduct.lift fun σ ↦
    biproduct.π (fun τ : OrderedCechIndex ι p ↦ summand 𝒰 ℱ p τ) σ ≫
      summandMap 𝒰 φ p σ

end AlgebraicGeometry.Scheme.ModuleCech.Ordered

end
