module
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
public import ReasLib.GroupTheory.PushoutI.Subgroup
public import ReasLib.GroupTheory.GroupExtension.Splitting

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

/-- Under trivial intersection with all conjugates of the amalgamated base, a subgroup of an
amalgamated free product decomposes as a free product of conjugate factor intersections and one
free subgroup factor. -/
theorem exists_freeProduct_decomposition_of_disjoint_base_conjugates
    (hφ : ∀ i, Function.Injective (φ i))
    (GStar : Subgroup (PushoutI φ))
    (htriv :
      ∀ p : PushoutI φ, Disjoint GStar (MulAut.conj p⁻¹ • (PushoutI.base φ).range)) :
    ∃ (κ : Type x) (K : κ → Subgroup GStar) (F : Subgroup GStar)
      (e : CoprodI (kuroshFactorFamily F K) ≃* GStar),
      IsKuroshFactorDecomposition GStar K F e ∧
        ∀ j, ∃ p : PushoutI φ, ∃ i : ι,
          K j = conjugateFactorIntersectionSubgroup φ GStar p i := sorry

end
