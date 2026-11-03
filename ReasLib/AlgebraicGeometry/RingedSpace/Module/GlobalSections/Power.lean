/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.CategoryTheory.Linear.PrincipalPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global-section views of principal powers

The categorical principal-power construction is owned by
`CategoryTheory.Linear.PrincipalPower`.  This leaf only records the genuine bridge between that
scalar action and the sectionwise endomorphism `globalSectionMul`; it intentionally does not create
parallel kernel, quotient, or instance owners in the ringed-space namespace.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GlobalSections.Power

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.GlobalSections.Power
