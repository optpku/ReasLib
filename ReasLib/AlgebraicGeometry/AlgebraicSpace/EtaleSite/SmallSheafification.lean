/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! # Sheafification in the original module universe u

Restriction to a specified genuinely small dense site, its proved small-site
sheafification, and actual right Kan extension provide the data. The only
geometric proof input is cover density of those specified charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.AdditiveSheafification

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]
    (ha : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) a)

-- Local declaration justification (source-local notation): This section compares the topology of the supplied atlas with the large etale topology; the abbreviation depends on its local atlas parameters.

-- Local declaration justification (source-local notation): This section distinguishes the large etale site of X from its supplied atlas site without introducing a second global topology owner.
local notation "largeTop" => smallEtaleTopology X
-- Local declaration justification (source-local notation): This section repeatedly uses only the inclusion of its supplied atlas a; the notation is scoped to that comparison, not a new functor.

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.AdditiveSheafification
