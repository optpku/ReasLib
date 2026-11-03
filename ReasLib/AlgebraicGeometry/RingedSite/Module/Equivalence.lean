/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences of module categories on ringed sites

A ringed equivalence induces equivalences on both inverse and direct image of module sheaves.
This is the categorical bridge used by property-specific invariance results; those results should
not reconstruct quasi-inverses or expose a chosen equivalence datum.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

end RingedSite.Hom
