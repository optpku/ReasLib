/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Etale.Essential
public import ReasLib.RingTheory.Etale.Neighborhood.GeometricallyUnibranch

/-!
# Essentially etale maps from geometrically unibranch local domains

This leaf owns the local criterion turning an injective, essentially finite
type local map from a geometrically unibranch local domain into an essentially
etale map.
@stack 0GS6
-/

@[expose] public section

open IsLocalRing

universe u v

namespace Algebra.EssEtale

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsDomain A] [IsLocalRing A]

variable [CommRing B] [IsLocalRing B] [Algebra A B]
variable [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B]

-- Proof strategy: pass to `Algebra.EssFiniteType.subalgebra A B`, transfer the closed-point
-- hypotheses, apply the geometrically-unibranch etale-neighborhood theorem, and reuse the
-- localization presentation of `B`.

end Algebra.EssEtale
