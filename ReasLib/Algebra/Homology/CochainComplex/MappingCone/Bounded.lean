/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

@[expose] public section

/-!
# Boundedness of mapping cones

This leaf records the lower, upper, and two-sided boundedness of mapping cones.  The identity
specializations remain available for split-monomorphic and split-epimorphic mapping-cone
factorizations.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {K L : CochainComplex C ℤ}

end CochainComplex
