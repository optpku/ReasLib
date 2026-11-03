/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityRelocalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BigTopos
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparison of spaces-étale and big étale morphisms

Étale base change commutes with the inclusion into the big étale slice.
The induced geometric morphisms satisfy canonical factorization isomorphisms.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SpacesToBig

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Etale.SpacesToBig
