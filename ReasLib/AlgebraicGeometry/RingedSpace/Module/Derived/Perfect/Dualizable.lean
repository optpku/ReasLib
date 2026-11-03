/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes and dualizability

For the canonical derived tensor product on `D(𝒪_X)`, perfectness is exactly right
dualizability.  The characterization is independent of a chosen internal-Hom structure; a
right internal Hom is needed only for its derived comparison maps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
