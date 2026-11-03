/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Triangle
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

variable {S : Scheme.{u}} [IsNoetherian S]
variable {X Y : Scheme.FiniteTypeSeparatedOver S}

/- Lemma 48.32.3: a distinguished triangle of bounded coherent derived objects on `X`
admits a positive inverse system of distinguished triangles on `Y` whose three vertex systems
present the compactly supported pushforwards of the original vertices along `f`. -/

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
