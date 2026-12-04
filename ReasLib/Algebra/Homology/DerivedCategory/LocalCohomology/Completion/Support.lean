/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion
public import ReasLib.Algebra.Module.Torsion.SupportColimit

/-!
# Support on the closed locus of an adic tower

This module reexports towers of local cohomology of adic quotients and the submodule
`Ideal.supportColimit I J M`. The latter is the supremum of the `J'`-primary components of
`M` for ideals `J' ≤ J` whose zero locus meets `V(I)` in the same subset as `V(J)`.
-/

@[expose] public section

open CategoryTheory DerivedCategory

noncomputable section

universe u

namespace CategoryTheory
namespace DerivedCategory
namespace LocalCohomology
namespace Completion

variable {A : Type u} [CommRing A]

end Completion
end LocalCohomology
end DerivedCategory
end CategoryTheory
