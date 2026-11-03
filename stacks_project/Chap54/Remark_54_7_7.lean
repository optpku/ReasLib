/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DualizingModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing.NormalSurface
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Remark 54.7.7 (1): An integral Noetherian normal scheme of dimension `2` has a
dualizing complex if and only if it has a dualizing module. -/

/- Remark 54.7.7 (2): A two-dimensional Noetherian normal local domain has a dualizing
complex if and only if it has a dualizing module. -/

/- Remark 54.7.7 (3): A normal modification of the spectrum of a two-dimensional
Noetherian normal local domain with a dualizing module has a dualizing module. -/

/- Remark 54.7.7 (4): The dualizing module on a normal modification can be chosen so
that its shift by `2` is normalized relative to the affine image of the base dualizing module. -/

