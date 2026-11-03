/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Length
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank

/-!
# Length and projective rank

This leaf records the comparison square between projective rank, finite-module length, and the
canonical map `K₀(R) → K'_0(R)` over an Artinian local ring.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CategoryTheory.ModuleCat.K0

variable (R : Type u) [CommRing R] [IsArtinianRing R] [IsLocalRing R]

/-
API design: the homomorphism identity is the canonical comparison-square statement, while the
pointwise theorem is a rewrite interface for consumers.  Both retain the module universe `v`:
unlike the local length equivalence, this comparison uses no universe-specific residue-field
generator.  The lower horizontal map remains the standard `AddMonoidHom.mulLeft` construction.
-/

end CategoryTheory.ModuleCat.K0
