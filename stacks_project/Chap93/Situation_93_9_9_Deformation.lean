/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.TwoAffineOpenCover

/-!
# Deformation categories of a two-chart affine cover

The shared two-chart deformation categories, together with the source-facing
abbreviation for the deformation category of the covered scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {X : Scheme.{u}}

variable (c : TwoAffineOpenCover X)
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))

#check (structureHom₁ Λ k c hX :
  c.U₁.toScheme ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
#check (algebraRing₁ Λ k c hX : Algebra k Γ(X, c.U₁))

#check (structureHom₂ Λ k c hX :
  c.U₂.toScheme ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
#check (algebraRing₂ Λ k c hX : Algebra k Γ(X, c.U₂))

#check (structureHomInf Λ k c hX :
  (c.U₁ ⊓ c.U₂).toScheme ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
#check (algebraRingInf Λ k c hX : Algebra k Γ(X, (c.U₁ ⊓ c.U₂)))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
