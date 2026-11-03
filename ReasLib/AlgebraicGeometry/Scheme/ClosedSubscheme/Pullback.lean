/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Structure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullbacks of closed subschemes
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.ClosedSubschemeStructure

open TopologicalSpace

end AlgebraicGeometry.Scheme.ClosedSubschemeStructure
