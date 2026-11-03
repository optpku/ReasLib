/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Restriction
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.TwoAffineOpenCover
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pair
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cofibered

/-!
# Pairing of open restrictions of scheme deformations

The product `Def_{U₁} ×_{C_Λ} Def_{U₂}` of the deformation categories of the
two affine opens, and the pairing of the two restriction functors from `Def_X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {X : Scheme.{u}} (c : TwoAffineOpenCover X)
variable (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
variable [AlgebraicGeometry.Flat hX]

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

end
