/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Flattening.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Flattening.Limit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 

section

/- Lemma 77.7.9 (1): In Situation 77.7.8, the functor `F_flat` satisfies the
sheaf property for the fpqc topology. -/

end

section

variable [QuasiCompact f] [LocallyOfFinitePresentation f] 

/- Lemma 77.7.9 (2): if `f` is quasi-compact and locally of finite presentation
and `ℱ` is of finite presentation, the flattening functor is limit preserving. -/

end
