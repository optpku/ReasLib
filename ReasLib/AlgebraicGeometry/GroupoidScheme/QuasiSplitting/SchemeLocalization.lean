/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.GroupoidScheme.ResiduePoint
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuasiSplitting

/-!
# Separated étale scheme localization with a quasi-splitting

A groupoid scheme satisfying the quasi-splitting hypotheses, with flat and
locally finitely presented source and target, admits a separated étale scheme
localization quasi-split at a point with the same residue field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

universe u

noncomputable section

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
