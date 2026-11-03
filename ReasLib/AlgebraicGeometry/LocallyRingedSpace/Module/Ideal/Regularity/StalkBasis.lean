/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Ideal.QuasiRegular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity.Implications

/-!
# Extending bases of ideal-stalk fibers

A basis of the residue-field fiber of an ideal stalk can be represented by ideal sections on a
neighborhood.  Under a regularity condition on the ideal sheaf, the representing sections may
be chosen to generate the restricted ideal sheaf and to have the corresponding stalkwise
regularity.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}}

end AlgebraicGeometry.LocallyRingedSpace
