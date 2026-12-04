/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Compactification
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Biproduct

/-!
# Additivity for localized Chern classes via compactification

This module re-exports the compactification setting for localized Chern classes,
including the Gysin map at infinity and proper pushforward. It brings this together
with biproducts of perfect complexes and the additive bivariant operations used in
the study of derived Chern classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
