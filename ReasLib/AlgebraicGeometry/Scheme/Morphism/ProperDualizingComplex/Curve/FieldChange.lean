/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.FieldChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve

/-!
# Curve duality and change of base field

This module combines the imports for duality on proper curves with those for
change of base field. They bring together proper dualizing complexes and
derived pullback of quasi-coherent complexes, the operation used to pull
such a complex back along a field extension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
