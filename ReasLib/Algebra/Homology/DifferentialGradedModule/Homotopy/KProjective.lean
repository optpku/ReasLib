/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Orthogonal
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Retract

/-!
# K-Projective Differential Graded Modules

K-projectivity is intrinsically left orthogonality to acyclic objects in the DG homotopy
category.  This leaf exposes its module-level inverse image, its localization criterion, and its
closure properties.
-/

@[expose] public section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace IsKProjective

end IsKProjective

namespace Homotopy

namespace KProjective

end KProjective

end Homotopy

end DifferentialGradedModule
