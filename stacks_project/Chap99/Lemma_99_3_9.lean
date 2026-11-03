/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor.Representability

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 99.3.9: For finite-type quasi-coherent modules `F` and `G`, if the base is
Noetherian, `f` is locally of finite type and quasi-separated, and `G` is flat over
the base with proper support, the Hom functor is affine and of finite presentation
over the base. -/

