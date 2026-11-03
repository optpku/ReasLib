/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuasiSplitting.SchemeLocalization

/-!
# Affine étale scheme localization with a quasi-splitting

A groupoid scheme satisfying the quasi-splitting hypotheses, with affine object
scheme and flat, locally finitely presented source and target, admits an
affine étale scheme localization quasi-split at a point with the same residue field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
