/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Components
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry

universe u v

/- Lemma 33.45.6: in the situation of Definition 33.45.3, the intersection number of a
`d`-dimensional closed subscheme is the multiplicity-weighted sum of the intersection numbers of
its `d`-dimensional irreducible components. -/

