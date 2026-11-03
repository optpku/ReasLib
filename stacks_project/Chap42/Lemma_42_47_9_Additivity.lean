/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Lemma_42_35_4_Additive
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Biproduct
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Biproduct
public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.Additive

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.IsPerfect

/- A binary biproduct of perfect derived modules is perfect. -/

end AlgebraicGeometry.RingedSpace.ModuleDerived.IsPerfect

namespace AlgebraicGeometry.ChernClass.Derived.IsDefined

/- Chern classes are defined for a binary biproduct when they are defined for both summands. -/

end AlgebraicGeometry.ChernClass.Derived.IsDefined

namespace AlgebraicGeometry.ChernClass.Derived

/- Newton classes of perfect derived modules are additive under binary biproducts. -/

end AlgebraicGeometry.ChernClass.Derived

namespace AlgebraicGeometry.BivariantClass.IsLocalizedExtension

/- The sum of two localized extensions is a localized extension of the sum. -/

end AlgebraicGeometry.BivariantClass.IsLocalizedExtension
