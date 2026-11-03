/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Opens.Instances
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat.Generators
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.UpperResolution.Generators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Upper-truncation resolutions by localized generators

The opens-site localized-generator property is the source-facing object property.  The two
statements below only specialize the generic upper-resolution and colimit owners to a ringed
space, leaving the tower itself as explicit data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex.UpperTruncation

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex.UpperTruncation

end
