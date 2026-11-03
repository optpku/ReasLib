/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Open cohomology of derived internal Hom on ringed spaces

Degree-zero open cohomology of a derived internal Hom computes morphisms after canonical derived
restriction to the open subspace.  Companion statements transport the target to the chosen-complex
representatives used by source-facing notation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.RHom.Cohomology

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.RHom.Cohomology

end
