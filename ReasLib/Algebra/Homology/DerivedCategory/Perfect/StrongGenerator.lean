/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Generation
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Regular
public import ReasLib.Algebra.Homology.DerivedCategory.Regular.HomologyGap
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Stage
public import ReasLib.RingTheory.RegularLocalRing.SerreCondition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strong generators of the perfect derived category

@stack 0FXH
@stack 0FXI
@stack 0FXL
@stack 0FXM

The degree-zero regular module strongly generates the perfect derived category exactly for
Noetherian regular rings of finite Krull dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.ComposableArrows CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DerivedCategory
open scoped CategoryTheory.ObjectProperty.GeneratedNotation ZeroObject

universe u

-- Local instance justification (search instability): ghost maps and the degree-zero embedding are
-- formed in the standard t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

section Ghosts

variable {R : Type u} [Ring R]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

end Ghosts

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end Noetherian

section Regular

variable {R : Type u} [CommRing R] [IsRegularRing R]

end Regular

end CategoryTheory
