/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal

@[expose] public section

open IsLocalRing

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {Λ k}

/- Definition 90.3.1 classical API compatibility checks. -/
#check (IsClassical Λ k : Prop)
#check (instIsClassicalResidueField :
  ∀ [IsCompleteLocalRing Λ], IsClassical Λ (ResidueField Λ))

#check (IsClassical.residueFieldIso : [IsClassical Λ k] → ResidueField Λ ≃ₐ[Λ] k)

end ArtinianLocalAlgCat
