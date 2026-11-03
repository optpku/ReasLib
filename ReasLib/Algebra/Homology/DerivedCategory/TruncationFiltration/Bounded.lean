/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TruncationFiltration
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
public import ReasLib.CategoryTheory.Filtration.Complex.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stage control for bounded truncation filtrations

For a bounded derived module, sufficiently high stages of the canonical upper-truncation
filtration are acyclic, while sufficiently low stage inclusions are quasi-isomorphisms.

@stack 0H7Z
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped ZeroObject

universe u

-- Local instance justification (instance diamond): use the standard derived localization for
-- module categories in this bounded specialization.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.TruncationFilteredPreimage

variable {R : Type u} [CommRing R]
variable [LocallySmall.{0} (ModuleCat R)] [WellPowered.{0} (ModuleCat R)]
  [HasWidePullbacks (ModuleCat R)] [HasCoproducts (ModuleCat R)]
  [InitialMonoClass (ModuleCat R)]

local notation "Mod" => ModuleCat R
local notation "DbMod" => Dᵇ(Mod)

end CategoryTheory.DerivedCategory.TruncationFilteredPreimage
