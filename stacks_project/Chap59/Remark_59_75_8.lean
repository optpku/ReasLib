/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.DirectImage
import ReasLib.AlgebraicGeometry.Scheme.Henselization.Fiber
import StacksCheckRecall

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Remark 59.75.8 (1): specialization commutes with the canonical comparison from
stalks of derived direct images to strict-henselian base-change cohomology, for every
scheme morphism and every unbounded étale complex. -/

/- Remark 59.75.8 (2): a morphism completing the geometric-fiber cohomology square
need not exist, even for quasi-compact quasi-separated morphisms and bounded-below
étale complexes. -/

