/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.AffineOpen.FiniteSet
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Characterization

/-!
# Relative ampleness and finite locally free descent

This module collects the effectivity interface for descent along finite
locally free covers together with affine open neighborhoods of finite
subsets and comparisons for projective morphisms. It uses the
characterizations of relative ampleness in terms of open covers of the
base and morphisms to relative projective spectra.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DescentData
namespace IsEffective

end IsEffective
end DescentData
end Scheme
end AlgebraicGeometry
