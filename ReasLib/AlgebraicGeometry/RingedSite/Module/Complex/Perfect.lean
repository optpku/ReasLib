/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect

@[expose] public section

/-!
# Perfect complexes on ringed sites

This file owns perfectness before passage to a derived category.  A perfect complex is locally
quasi-isomorphic to a strictly perfect complex; both the object property and its full subcategory
are available without importing derived-category infrastructure.
-/

open CategoryTheory
open CategoryTheory.Limits
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

section Model

variable  [UnivLE.{max u v, w}]

end Model

section Local

variable  [UnivLE.{max u v, w}]

namespace Perfect

end Perfect

end Local

end RingedSite.CochainComplex

-- These definitions expose their local models explicitly; their computational/witness content
-- must not depend on `sorryAx`.
