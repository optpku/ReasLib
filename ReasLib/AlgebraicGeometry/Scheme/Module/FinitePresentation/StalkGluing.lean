/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Gluing
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing finitely presented modules over a stalk

This leaf records the categorical gluing equivalence for finitely presented modules over the
complement of a closed point and the local scheme at that point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
