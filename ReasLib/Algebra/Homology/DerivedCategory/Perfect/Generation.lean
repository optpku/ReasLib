/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Generated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generation of the perfect derived category

@stack 0ATI

The degree-zero regular module generates the full perfect derived category as a saturated
triangulated subcategory and is its classical triangulated generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.ObjectProperty

universe u

-- Local instance justification (search instability): the degree-zero embedding is formed in the
-- standard t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [Ring R]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "PerfectObj" => (DerivedCategory.IsPerfect : ObjectProperty DMod)

end CategoryTheory
