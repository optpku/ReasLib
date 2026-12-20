/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective.TangentSpace

/-!
# Infinitesimal automorphisms of a finite-projective deformation

For a finite-dimensional vector space, endomorphisms give all infinitesimal
automorphisms of the canonical dual-number deformation.
-/

@[expose] public section

open CategoryTheory
open Functor.Fiber
open scoped DualNumber

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat.FiniteProjective

set_option backward.privateInPublic true

/-- The infinitesimal generator `ε` as an element of the dual-number carrier. -/
private def epsCarrier : (ArtinianLocalAlgCat.dualNumber Λ k).carrier := DualNumber.eps

/-- `epsCarrier` is the dual-number generator `ε`. -/
theorem epsCarrier_eq : epsCarrier Λ k = DualNumber.eps := rfl

/-- Endomorphisms of a finite-dimensional vector space form a finite-dimensional space. -/
theorem finiteDimensional_end (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : FiniteDimensional k (Module.End k V) := inferInstance

end ArtinianLocalAlgCat.FiniteProjective
