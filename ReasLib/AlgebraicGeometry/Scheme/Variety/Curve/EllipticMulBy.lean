/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.WeilTrace
public import ReasLib.CategoryTheory.Monoidal.Grp.MulBy

/-!
# Multiplication endomorphisms of elliptic curves
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicCycle AlgebraicGeometry.RelativePicard
open AlgebraicGeometry.AbelianVariety AlgebraicGeometry.Curve
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (E : SchemeOverField k) [Curve E] [Smooth E.hom] 
  [GrpObj E] [AbelianVariety E]

end AlgebraicGeometry.Curve
