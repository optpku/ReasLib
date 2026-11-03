/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PhPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PhPrecoverage.ChosenSite

/-!
# Chosen big ph sites of algebraic spaces

The shared ph precoverage and chosen-site specialization are checked here for
source-facing consumers of this module.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (phPrecoverage : ∀ {S : Scheme.{u}}, Precoverage (AlgebraicSpace S))

#check (ChosenBigPhSite : Scheme.{u} → Type (u + 2))

end AlgebraicGeometry.AlgebraicSpace
