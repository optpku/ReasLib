/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section

/-!
# The dual-number extension morphism in `ArtinianLocalAlgCat`

The source map `k ⟶ k[ε]`, `a ↦ a`, as a morphism of residue-identified Artinian local
`Λ`-algebras, together with its composite with the canonical projection `k[ε] ⟶ k`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
