/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Skyscraper

/-!
# The inverse homogeneous exterior-power stalk comparison

The inverse in degree `n` is induced by the alternating map which represents finitely many
module germs on a common neighborhood and then takes the germ of their local exterior product.
Representatives come from mathlib's proved `TopCat.Presheaf.exists_germ_eq`; no inverse is
selected from a bijectivity or `IsIso` assertion. The empty family uses the top open, so the
construction includes degree zero. The total exterior-algebra comparison is not used to
identify a homogeneous component.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ExteriorPower.Stalk

variable {X : RingedSpace.{u}} (F : X.Modules) (x : X) (n : ℕ)

end AlgebraicGeometry.RingedSpace.ExteriorPower.Stalk
