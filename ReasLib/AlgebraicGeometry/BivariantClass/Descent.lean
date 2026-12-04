/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.TrivialRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFamily

/-!
# Bivariant restriction and Chow descent

This module collects bivariant restriction, cycle-level Gysin maps for sections
whose line bundles become trivial on their zero schemes, and the Chow group
interface for relative projective-line families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
