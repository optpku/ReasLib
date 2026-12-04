/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern.Commutation

/-!
# Commutation imports for operational Chern classes

This module brings together the operational Chern class interface, including
cap products compatible with flat pullback, Gysin maps, and pushforward,
and the first Chern class commutation imports. The latter include bivariant
composition, restriction, and the algebraic center.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology.ChernClass

end AlgebraicGeometry.ChowCohomology.ChernClass
