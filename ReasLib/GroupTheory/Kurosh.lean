/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
public import ReasLib.GroupTheory.PushoutI.Subgroup
public import ReasLib.GroupTheory.GroupExtension.Splitting

/-!
# Kurosh free product decompositions

This file defines a witness that a subgroup is a free product of one free
subgroup and an indexed family of other subgroups. The factors are indexed by
`Option`, with `none` selecting the free factor.

`IsKuroshFactorDecomposition` records that the chosen free product equivalence
takes each canonical factor map to the corresponding subgroup inclusion.
-/

universe u v w x y

open Monoid
open scoped Pointwise

public section

variable {G : Type y} [Group G]

/-- The `Option`-indexed family selecting a distinguished subgroup and an indexed subgroup family. -/
abbrev kuroshFactors {κ : Type x} (F : Subgroup G) (K : κ → Subgroup G) :
    Option κ → Subgroup G :=
  fun
    | none => F
    | some j => K j

/-- The dependent carrier family used as the summand family for an indexed free product. -/
abbrev kuroshFactorFamily {κ : Type x} (F : Subgroup G) (K : κ → Subgroup G) :
    Option κ → Type _ :=
  fun i ↦ (kuroshFactors F K i : Type _)

/-- Each summand carrier inherits the canonical group structure of its subgroup. -/
instance instGroupKuroshFactorFamily {κ : Type x} (F : Subgroup G) (K : κ → Subgroup G)
    (i : Option κ) : Group (kuroshFactorFamily F K i) := by
  simpa [kuroshFactorFamily] using
    (inferInstance : Group ((kuroshFactors F K i : Subgroup G) : Type _))

/-- A free-product decomposition witness with one distinguished free subgroup factor. -/
structure IsKuroshFactorDecomposition {κ : Type x}
    (H : Subgroup G) (K : κ → Subgroup H) (F : Subgroup H)
    (e : CoprodI (kuroshFactorFamily F K) ≃* H) : Prop where
  /-- The distinguished factor is free. -/
  freeFactor_isFree : IsFreeGroup F
  /-- Each free-product inclusion agrees with the corresponding subgroup inclusion. -/
  comp_of (i : Option κ) :
      e.toMonoidHom.comp
        (CoprodI.of : kuroshFactorFamily F K i →* CoprodI (kuroshFactorFamily F K)) =
      (kuroshFactors F K i).subtype

namespace IsKuroshFactorDecomposition

variable {κ : Type x} {H : Subgroup G} {K : κ → Subgroup H} {F : Subgroup H}
variable {e : CoprodI (kuroshFactorFamily F K) ≃* H}

/-- The equivalence parameter carried by a Kurosh factor decomposition witness. -/
def equivalence (h : IsKuroshFactorDecomposition H K F e) :
    CoprodI (kuroshFactorFamily F K) ≃* H :=
  e

/-- The distinguished factor inclusion is the subgroup inclusion `F ↪ H`. -/
theorem freeFactor_comp_of (h : IsKuroshFactorDecomposition H K F e) :
    e.toMonoidHom.comp
        (CoprodI.of : kuroshFactorFamily F K none →* CoprodI (kuroshFactorFamily F K)) =
      F.subtype := by
  simpa [kuroshFactorFamily, kuroshFactors] using h.comp_of none

/-- Each indexed factor inclusion is the subgroup inclusion `K j ↪ H`. -/
theorem factor_comp_of (h : IsKuroshFactorDecomposition H K F e) (j : κ) :
    e.toMonoidHom.comp
        (CoprodI.of : kuroshFactorFamily F K (some j) →* CoprodI (kuroshFactorFamily F K)) =
      (K j).subtype := by
  simpa [kuroshFactorFamily, kuroshFactors] using h.comp_of (some j)

end IsKuroshFactorDecomposition

variable {ι : Type u} {A : Type v} {H : ι → Type w}
variable [Group A] [∀ i, Group (H i)]
variable (φ : ∀ i, A →* H i)

end
