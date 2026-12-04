/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison

/-!
# Determinant pullback and relative differentials

This module re-exports the determinant pullback and relative differentials
comparison modules. Together they provide the setting for comparing
determinant lines under base change, including the canonical isomorphism
between the two iterated pullbacks of a module around a commutative square.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Tate

open PerfectDerived.TorNegOneZero

namespace DeterminantComparison

end DeterminantComparison

namespace DeterminantSystem

end DeterminantSystem

end AlgebraicGeometry.Scheme.Hom.Tate
