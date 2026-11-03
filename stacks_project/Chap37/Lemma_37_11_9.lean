/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits

universe u

/- Lemma 37.11.9: if `T` is affine, `F` and `G` are quasi-coherent `T`-modules,
and `F` is locally projective, then the first cohomology of `internalHom F G` vanishes. -/

