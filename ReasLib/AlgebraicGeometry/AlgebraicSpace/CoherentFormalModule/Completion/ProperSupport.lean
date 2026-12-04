/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Affine.QuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.ProperSupport

/-!
# Proper support and adic completion of coherent modules

The setting is an algebraic space over a Noetherian ring complete for an ideal `I`.
The imports provide ideal-power and adic completion tools and the proper-support
conditions for coherent modules and coherent formal modules. For a coherent
formal module, proper support is tested on its first stage, over the reduction
modulo `I`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
  [IsAdicComplete I A] {X : AlgebraicSpace (Spec (CommRingCat.of A))}

end AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
