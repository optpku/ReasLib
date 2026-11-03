/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Stalk
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.Projection
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Product
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.HenselCompletion

/-!
# Products of local comparisons of scheme deformations

Taking stalks at a family of points, henselizing the resulting local rings,
and completing them give based functors of deformation categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing RingPairCat
open scoped BasedFunctor

universe u

noncomputable section

namespace FlatSchemeCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
variable [AlgebraicGeometry.Flat hX]
variable {ι : Type u}

variable [henselianPairInclusion.IsRightAdjoint]

end FlatSchemeCat

end

