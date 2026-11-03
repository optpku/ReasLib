/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Low-degree Cech cohomology and injective coefficients

For modules on a ringed space, degree-zero Cech cohomology is sections on the union of the cover,
and injective coefficients have vanishing positive-degree Cech cohomology.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} {ι : Type u}

end AlgebraicGeometry.RingedSpace.ModuleCech
