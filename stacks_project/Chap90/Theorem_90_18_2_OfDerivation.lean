/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Derivation

/-!
# Canonical map from derivations to a functor tangent space

The canonical derivation map and its linear companion are provided by the shared
predeformation API. The residue-point abbreviation preserves the existing source API.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat TrivSqZeroExt
open CategoryTheory.Functor.IsPredeformationFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor.IsPredeformationFunctor

end CategoryTheory.Functor.IsPredeformationFunctor

end
