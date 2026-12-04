/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.ObjectPullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent

/-!
# Objectwise pullback and quasi-coherent modules

This module brings together the framework for quasi-coherent modules on categories fibred
in groupoids and the objectwise pullback construction. For an object `x` lying over a scheme
`U`, this construction pulls a sheaf of modules back to the fppf site `(Sch/U)_fppf`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver
