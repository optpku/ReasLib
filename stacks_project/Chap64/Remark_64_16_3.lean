/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupportTrace
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.WeilTrace
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.CompactSupportTrace
open AlgebraicGeometry.AlgebraicCycle AlgebraicGeometry.RelativePicard
open AlgebraicGeometry.AbelianVariety AlgebraicGeometry.Curve
open CategoryTheory.DerivedCategory Opposite ComplexShape
open scoped AlgebraicGeometry MonoidalCategory Ring CategoryTheory.MonObj

universe u

/- Remark 64.16.3: even though the argument of
`lefschetzTraceFormula_compactSupport` consists of reductions and mostly
algebra, that compact-support trace formula (Theorem 64.16.1) is much
stronger than Weil's geometric trace formula `weilTraceFormula`
(Theorem 64.14.4) because its coefficient input is `K` in
`EtaleConstructibleTorFinite`, not merely constant coefficients. -/

