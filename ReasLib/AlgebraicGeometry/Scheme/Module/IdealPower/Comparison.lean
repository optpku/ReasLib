/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Cover
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Topology.Sheaves.Glue

/-!
# Linear comparisons on finite basic-open covers

This leaf owns the common glue-and-colimit construction used by ideal-power
Hom systems.  A concrete local-fraction formula belongs to the consumer leaf;
the finite-cover, linear, and sequential-colimit plumbing belongs here.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry PrimeSpectrum
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Stage data for a linear comparison over the basic-open cover determined by `G`. -/
structure IdealComplementStage (G : I.FiniteGeneratingFamily) (M : ModuleCat.{u} A) where
  /-- The `A`-module at each stage. -/
  stage : ℕ → ModuleCat.{u} A
  /-- The transition from stage `n` to stage `n + 1`. -/
  transition : ∀ n, stage n ⟶ stage (n + 1)
  /-- The local section attached to an element at each basic open. -/
  localSection : ∀ (n : ℕ), (x : stage n) → ∀ i : G.Index,
    ((tildePresheaf M).obj (Opposite.op (G.basicOpen i)) : Type u)
  /-- The local sections satisfy the sheaf compatibility condition. -/
  compatible : ∀ (n : ℕ) (x : stage n),
    TopCat.Presheaf.IsCompatible
      (tildePresheaf M)
      G.basicOpen
      (localSection n x)

namespace IdealComplementStage

variable {G : I.FiniteGeneratingFamily} {M : ModuleCat.{u} A}

end IdealComplementStage

variable {G : I.FiniteGeneratingFamily} {M : ModuleCat.{u} A}

namespace IdealComplementStage.IsLinear

variable {G : I.FiniteGeneratingFamily} {M : ModuleCat.{u} A}

end IdealComplementStage.IsLinear

end AlgebraicGeometry.Scheme.Modules
