/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.ResiduePoint
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuasiSplitting

/-!
# Residue-field points and quasi-splitting of groupoid schemes

This module re-exports the construction of the residue-field scheme
`Spec(κ(u))` over the base at an object point `u`, its map to the object
scheme, and the points induced by morphisms from it to algebraic spaces. It
also re-exports the hypotheses for quasi-splitting at `u`. The source and
target maps are separated and locally of finite type, and the source map is
quasi-finite at the identity arrow of `u`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
