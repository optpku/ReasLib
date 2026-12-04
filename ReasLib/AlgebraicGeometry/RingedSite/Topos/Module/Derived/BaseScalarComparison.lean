/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.ScalarComparison
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition

/-!
# Derived scalar comparisons for ringed topoi

This module re-exports the derived pullback and pushforward adjunction for modules on ringed
topoi, the comparison of derived sections, and the derived extension and restriction of
scalars adjunction. It also re-exports the canonical isomorphism between restriction along
a composite ring map and iterated derived restriction.
-/

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace RingedSite.ToposHom

-- Local instance justification (defeq pin): scalar comparisons must retain the canonical Hom.ModuleDerived localization used by the derived adjunction.

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

variable {R S : Type w} [CommRing R] [CommRing S]

variable (σ : R →+* S) 

end RingedSite.ToposHom
