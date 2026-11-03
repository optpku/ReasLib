/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

/-!
Sections on an open subset, viewed over the global section ring, are owned by
`ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal`.
The old Chapter 20 names remain thin compatibility abbreviations in that owner; this file is
the source-facing recall block only.
-/

/- Definition 20.14.1.1 / Sections on open global: restriction of scalars and its derived functor. -/
@[stacks 01BH "restriction of section scalars"]
#check @AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal.restrictionToGlobal

@[stacks 01BH "sections over global scalars"]
#check @AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal.functor

/- Compatibility checks for existing Chapter 20 downstream files. -/
#check @moduleSectionsRestrictionToGlobalFunctor
#check @moduleSectionsOverGlobalFunctor

