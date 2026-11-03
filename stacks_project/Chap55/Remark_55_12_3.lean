/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Contraction.Genus
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Contraction.Weights
public import ReasLib.AlgebraicGeometry.NumericalType.ContractionComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumericalType
open scoped AlgebraicGeometry

universe u

/- Remark 55.12.3 (1): Geometric contraction preserves the surviving multiplicities. -/

/- Remark 55.12.3 (2): Geometric contraction has the numerical Schur-complement intersection formula. -/

/- Remark 55.12.3 (3): The geometric genus uses the actual geometric weights in the same rational formula. -/

/- Remark 55.12.3 (4): Geometric weights are positive divisors of the original weights. -/

/- Remark 55.12.3 (5): With incidence, the geometric weight also divides the exceptional weight (recorded erratum). -/

/- Remark 55.12.3 (6): Numerical weights are maximal among positive divisors giving integral genus. -/

/- Remark 55.12.3 (7): The numerical natural genus satisfies the exact rational formula. -/

/- Remark 55.12.3 (8): The concrete Picard comparison is injective for every dividing retained weight choice. -/

