/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NormalizationDegree

/-!
# Dimension functions and normalization degrees

This module re-exports relative dimension functions, obtained by adding the
residue field transcendence degree at a source point to the value of the
target dimension function at its image. It also brings together relative
normalization of dualizing complexes and the ingredients for tracking the
cohomological shifts used in local normalization.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo

open RingedSpace.ModuleDerived

end AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo
