/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.ProjectionFormula
import StacksCheckRecall

/-!
# Projection formula for smooth schemes

Integral Chow homology is interpreted componentwise on the clopen loci of constant
smooth dimension. This retains arbitrary smooth schemes and locally finite cycles;
the completed operations agree with ordinary total Chow operations where applicable.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.62.4. A proper morphism between arbitrary schemes smooth over a field
has a Gysin map and satisfies the integral intersection projection formula. -/

