/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials.Descent

/-!
# Alternative constructions of the sheaf of differentials

Three étale descent presentations recover the canonical relative differential sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.Differentials
open AlgebraicGeometry.AlgebraicSpace.QCoh

universe u

/- Remark 76.7.5. Relative differentials can be constructed by étale glueing. -/

