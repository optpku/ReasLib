/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

/-!
# Ingredients for dualizing complexes on ringed spaces

This module brings together pseudo-coherence for derived sheaves of modules on a ringed
space, injective amplitude in derived categories, and functoriality of internal Hom in
closed monoidal categories. The internal-Hom API includes contravariant functoriality in
the first variable, covariant functoriality in the second, and the adjunction with tensor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace IsDualizingComplex

end IsDualizingComplex

end AlgebraicGeometry.RingedSpace.ModuleDerived
