/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Tate
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Tensor

/-!
# Canonical comparison for relative differentials

This module collects the comparison of iterated pullbacks of scheme modules around
a commutative square, Tate relative dualizing theory and its cotangent determinant
comparisons, and tensor products of regular sections on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.RelativeDifferentials

namespace CanonicalComparison

end CanonicalComparison

namespace ComparisonRule

end ComparisonRule

namespace IsComparisonRule

end IsComparisonRule

namespace ComparisonRule

end ComparisonRule

end Scheme.RelativeDifferentials
end AlgebraicGeometry
