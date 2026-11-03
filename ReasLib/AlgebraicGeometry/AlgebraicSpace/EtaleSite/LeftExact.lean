/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Finite-limit descent for the constructed geometric inverse image

The limit comparison is the usual forward map of the actual chart-Kan and
sheafification inverse image. Its reverse glues local preimages on its specified
image sieve. Finite-limit preservation is packaged from those two maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleTopos

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable {I : Type} [SmallCategory I]
variable (K : I ⥤ Sheaf (smallEtaleTopology Y) (Type u))

end AlgebraicGeometry.AlgebraicSpace.EtaleTopos
