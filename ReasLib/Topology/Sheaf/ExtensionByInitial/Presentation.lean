/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Constant
public import ReasLib.Topology.Sheaf.Presentation
public import ReasLib.Topology.Sheaves.Types.Colimits
public import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Presentations by lower-shriek constant sheaves

This module contains generator and presentation results for `Type`-valued sheaves built from the
lower-shriek constant functors on open subspaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open scoped TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.ExtensionByInitial.Constant

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

/-- A basis open together with a section of `F` on that open. -/
@[stacks 0CAH "basis sections"]
def BasisSection (B : Set (Opens X)) (F : TopCat.Sheaf (Type u) X) :=
  Σ U : B, F.presheaf.obj (Opposite.op (U : Opens X))

namespace BasisSection

/-- The basis open supporting a basis section. -/
def toOpen {B : Set (Opens X)} {F : TopCat.Sheaf (Type u) X}
    (i : BasisSection B F) : Opens X :=
  i.1

/-- The section carried by a basis section. -/
def value {B : Set (Opens X)} {F : TopCat.Sheaf (Type u) X}
    (i : BasisSection B F) : F.presheaf.obj (Opposite.op (toOpen i)) :=
  i.2

end BasisSection

end TopCat.Sheaf.ExtensionByInitial.Constant

end

end
