/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Derivation
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.DualNumber

/-!
# Derivations and tangent vectors of predeformation functors

The canonical derivation-to-tangent map pushes the unique residue value forward
along the dual-number morphism associated to a derivation.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor.IsPredeformationFunctor

end CategoryTheory.Functor.IsPredeformationFunctor

end
