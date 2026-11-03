/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Remark 37.48.8: the identity on `Over S` induces the comparison morphism
from the big ph topos to the big fppf topos. -/

/- The underlying identity functor is a morphism of sites in the required direction. -/

/- Direct image preserves the underlying presheaf. -/

/- Inverse image is canonically ph sheafification. -/

/- Composition gives the ph comparisons with all five standard topologies. -/

