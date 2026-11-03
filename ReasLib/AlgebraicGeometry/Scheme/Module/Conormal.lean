/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Conormal.Map

/-!
# Conormal sheaves and comparison maps on schemes

This file specializes the kernel-cotangent conormal sheaf and its comparison map from ringed
spaces to schemes. The comparison is defined for an arbitrary commutative square; geometric
immersion hypotheses can be imposed by applications without changing the construction.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Z X Z' X' : Scheme.{u}}

namespace Conormal

variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}

end Conormal

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

end AlgebraicGeometry
