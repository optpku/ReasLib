/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme

/-!
# Spec(k[ε]) as an object of `Over S`

The dual numbers `k[ε]` determine `Spec(k[ε]) ⟶ S` through a chosen affine open
`Spec(Λ) ⊂ S`, together with the structure map `Spec(k[ε]) ⟶ Spec(k)` over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (k : Type u) [Field k] [Algebra Λ k] [Module.Finite Λ k]

/-- The object `Spec(k[ε]) ⟶ S` of `Over S` obtained from `ArtinianLocalAlgCat.dualNumber`. -/
def specDualNumber : Over S :=
  specOver openImmersion (ArtinianLocalAlgCat.dualNumber Λ k)

variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]

end AlgebraicGeometry.GroupoidsOver.Predeformation
