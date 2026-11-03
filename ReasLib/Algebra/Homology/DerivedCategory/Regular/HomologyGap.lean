/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import ReasLib.RingTheory.GlobalDimension.Regular
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology gaps over regular rings

@stack 0FXJ
@stack 0FXK

Finite global dimension turns a sufficiently wide cohomology gap into morphism vanishing.  For a
perfect complex, that vanishing splits the corresponding truncation triangle.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DerivedCategory DerivedCategory.TStructure

universe u

-- Local instance justification (search instability): the gap statements use the standard
-- t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R] [IsRegularRing R]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

end CategoryTheory
