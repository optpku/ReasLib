/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuasiSplitting.ResiduePoint

/-!
# Étale localization for quasi-splitting

This module re-exports the residue-point API for groupoid schemes together with
the quasi-splitting hypotheses. These hypotheses concern the source and target
maps and quasi-finiteness of the source at the identity arrow of a chosen point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
