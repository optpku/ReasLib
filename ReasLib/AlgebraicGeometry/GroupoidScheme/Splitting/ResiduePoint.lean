/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.ResiduePoint
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Splitting

/-!
# Stabilizer-support residue-field points of the finite-part localization

A scheme point `u` of the object scheme of a groupoid scheme determines the
stabilizer-support open `Z_u` in the source fibre over `Spec(κ(u))` and the
classifying morphism of the pair `(u, Z_u)` into the finite-part object space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
