/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-!
# Commutative-ring sheafification in the original coefficient universe

Restrict to the supplied small atlas site, apply native small-site ring
sheafification, and extend by the actual right Kan functor. The comparison
and Hom correspondence specify the adjunction data; only their geometric
descent and finite-limit laws may be deferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CommRingSheafification

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]
    (ha : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) a)

-- Local notation names the actual small site belonging to the supplied atlas.

-- Local notation names the original site being sheafified.
local notation "spaceTopology" => smallEtaleTopology X
-- Local notation names the specified chart inclusion used in each comparison.

end AlgebraicGeometry.AlgebraicSpace.CommRingSheafification
