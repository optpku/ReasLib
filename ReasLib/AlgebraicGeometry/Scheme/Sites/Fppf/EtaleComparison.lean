/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CatCommSq
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig


/-!
# Imports for fppf and étale site comparisons

This module re-exports the big fppf slice functors, including postcomposition
and its right adjoint, pullback. It also gathers the fppf comparison imports,
the functors relating the small and big étale sites, and the categorical
framework for commutative squares of functors.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Fppf

end AlgebraicGeometry.Scheme.Fppf

end

end
