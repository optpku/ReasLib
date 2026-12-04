/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Locality
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.RingDimension

/-!
# Dualizing complexes and universal catenarity

This module re-exports the locality imports for dualizing complexes and the
open-cover and affine-coordinate-ring criteria for universal catenarity of
locally Noetherian schemes. It also exposes ring dimension theory in the
dualizing-complex setting, including the dimension function imports.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
