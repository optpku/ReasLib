/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Stalk.Smooth
import StacksCheckRecall

/-!
# Isolated singularities of scheme deformation categories
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor RingPairCat
open scoped BasedFunctor

universe u

namespace FlatSchemeCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
variable [AlgebraicGeometry.Flat hX]
variable {ι : Type u} [Finite ι]

/- Lemma 93.16.3
For a separated finite-type scheme over a field of dimension at most one,
smooth away from the distinct closed points in a finite family, the canonical
stalk comparison is smooth. The following product henselization and completion
comparisons are smooth and induce isomorphisms on tangent spaces. -/

variable [henselianPairInclusion.IsRightAdjoint]

end FlatSchemeCat
