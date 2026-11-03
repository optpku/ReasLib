/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Unibranch
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.Unramified.Basic

@[expose] public section

/-!
# Etale basic opens over geometrically unibranch points

This leaf owns the local algebra statement that an unramified map from a
domain becomes etale on a principal open when the source prime localization
is geometrically unibranch and the induced map of local rings is injective.
The target prime determines its contraction, so no separate prime or
`LiesOver` witness is part of the reusable interface.

@stack 0GSC
-/

universe u v

namespace Algebra.UnramifiedAt

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B] [IsDomain A]

-- Proof strategy: shrink to a standard-etale neighborhood, select the branch determined by
-- the injective local map, and descend the resulting iterated localization to one basic open.

end Algebra.UnramifiedAt
