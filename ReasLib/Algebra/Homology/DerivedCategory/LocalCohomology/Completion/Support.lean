/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion
public import ReasLib.Algebra.Module.Torsion.SupportColimit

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
