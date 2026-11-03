/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Cohomology.BoundedBelow
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.Presheaf
open AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.Cohomology

/- Lemma 20.7.3: the underlying additive sheaf of a higher direct image is the sheafification of
the pushed-forward cohomology presheaf. -/

-- The bounded-below companion uses the canonical bounded/unbounded comparison before
-- sheafifying the inverse-image hypercohomology presheaf.

-- Generic owners retained at the two reusable layers.

