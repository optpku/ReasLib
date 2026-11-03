/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Bounded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded.FiniteProjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.KProjective
public import ReasLib.CategoryTheory.Preadditive.CompactObject

/-!
# Finite K-Projective Models of Compact Derived Objects

This leaf owns the finite K-projective object property and its compactness comparison.  Over a
bounded cochain DGA, compact derived objects form precisely the essential image of this property.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace FiniteKProjective

end FiniteKProjective

namespace Derived.FiniteKProjective

end Derived.FiniteKProjective

end DifferentialGradedModule
