/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.FlatBaseChange
import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.BaseChange
import StacksCheckRecall

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 30.5.2 (Flat base change): for a cartesian square of schemes with flat base morphism
and quasi-compact, quasi-separated vertical morphism, pullback identifies every higher direct
image of a quasicoherent module with the higher direct image of its pullback. -/

/- Over affine bases, the same comparison is extension of scalars on canonical cohomology
modules. -/

