/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.BaseChange
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

/-
Lemma 30.5.3 (Finite locally free base change): for a cartesian square over `Spec A` and
`Spec B`, extension of scalars along a finite locally free `A`-algebra identifies the
cohomology of a quasicoherent module with the cohomology of its pullback in every degree.
-/

