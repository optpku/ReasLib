/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.GradedObject.Duality

/-!
# Derived Ext and finite total dimension

This module re-exports degreewise finiteness for derived Ext on proper
schemes over a Noetherian affine base, along with the perfect-complex
cohomology detection imports and bounded derived subcategories. It also
exposes finite total dimension for graded vector spaces, which requires
finite-dimensional graded pieces and only finitely many nonzero degrees.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded
open scoped DerivedExt DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace DerivedExt

end DerivedExt
end Hom
end Scheme
end AlgebraicGeometry
