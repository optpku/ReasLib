/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative.AffineRestriction
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative.Homothety

/-!
# Affine restriction and the dualizing homothety map

This module re-exports the affine restriction imports for relative dualizing
complexes along flat, locally finitely presented morphisms. It also exposes
the algebraic homothety imports, which concern the map from the unit to the
derived internal endomorphisms of a relative dualizing complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
