/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ExactSequence
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle

/-!
# Total Chern classes on vector-bundle K-theory

Total Chern classes are packaged as central units in the completed nonnegative
Chow ring and descended through the short-exact relations defining vector-bundle `K₀`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.Scheme.VectorBundleK0
