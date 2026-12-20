/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Complete
public import ReasLib.CategoryTheory.Filtration.Complex.Cohomology
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Complex.Representatives
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Presentation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageZeroColumn
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Filtration.Morphism.LimitRepresentatives
public import Mathlib.Data.Int.Interval

/-!
# Convergence of Spectral Sequences of Filtered Complexes

@stack 012U
@stack 012W

Convergence is first defined relative to explicit eventual cycle and boundary representatives
`Z_∞`, `B_∞` of the filtered complex (Stacks 012Q).  Weak convergence (Stacks 012U) asks that the
identification of `gr^p H^n` as a subquotient of `E_∞^{p,n-p}` be an equality; following
Stacks 012V this is expressed by equality of the eventual and intrinsic representatives, not by
an abstract isomorphism of objects.  This reusable core does not require every subobject lattice
in the ambient category to be complete.  The unqualified predicates record the existence of the
eventual representatives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory
namespace FilteredComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Cohomology.Convergence

/-- Explicit eventual boundary and cycle representatives of a filtered complex in every degree.
In degree `n`, the boundary representatives are those of the incoming differential
`K^{n-1} → K^n` and the cycle representatives are those of the outgoing differential
`K^n → K^{n+1}`; both are subobjects of `K^n`.  These are the objects `B_∞` and `Z_∞` whose
existence is assumed in Stacks 012Q.  By `FilteredObject.Hom.LimitRepresentatives.eq` such a
package is unique when it exists. -/
@[stacks 012Q "explicit eventual cycle and boundary representatives of a filtered complex"]
structure LimitRepresentatives (K : FilteredComplex C) where
  /-- The eventual boundary representatives of the differential entering degree `n`. -/
  boundary : ∀ n : ℤ, FilteredObject.Hom.LimitRepresentatives (K.d (n - 1) n)
  /-- The eventual cycle representatives of the differential leaving degree `n`. -/
  cycle : ∀ n : ℤ, FilteredObject.Hom.LimitRepresentatives (K.d n (n + 1))

namespace IsWeakAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end IsWeakAlong

namespace AbutsAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end AbutsAlong

namespace ConvergesAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end ConvergesAlong

end Cohomology.Convergence

namespace HasFiniteFiltrations

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

private theorem kernel_le_pullback {X Y : FilteredObject C ℤᵒᵖ} (f : X ⟶ Y)
    (Z : Subobject Y.X) :
    kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj Z := by
  apply Subobject.le_of_factors
  rw [pullback_factors_iff, Subobject.factors_iff]
  exact ⟨0, zero_comp.trans (kernelSubobject_arrow_comp f.hom).symm⟩

private theorem pullback_bot_eq_kernel {X Y : FilteredObject C ℤᵒᵖ} (f : X ⟶ Y) :
    (Subobject.pullback f.hom).obj ⊥ = kernelSubobject f.hom := by
  apply le_antisymm
  · show (Subobject.pullback f.hom).obj ⊥ ≤ kernelSubobject f.hom
    apply le_kernelSubobject
    rw [← (Subobject.isPullback f.hom ⊥).w, Subobject.bot_arrow, comp_zero]
  · show kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj ⊥
    exact kernel_le_pullback f ⊥

private theorem boundary_isLUB_of_finite {X Y : FilteredObject C ℤᵒᵖ} (f : X ⟶ Y)
    (hX : X.filtration.IsFinite) (p : ℤ) :
    IsLUB (Set.range fun r : ℕ ↦ f.boundaryRepresentative r p)
      (f.imageRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.imageRepresentative p ∈ upperBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf (inf_le_right.trans (imageSubobject_comp_le _ _)) inf_le_left
  · change ∀ Z ∈ upperBounds _, f.imageRepresentative p ≤ Z
    intro Z hZ
    obtain ⟨a, _, ha, _⟩ := X.filtration.isFinite_iff_toDecreasing.mp hX
    change X.subobject (op a) = ⊤ at ha
    let r : ℕ := (p + 1 - a).toNat
    have htop : X.subobject (op (p - r + 1)) = ⊤ :=
      top_unique (ha ▸ X.filtration.antitone (by dsimp [r]; omega))
    have : IsIso (X.filtration.ι.app (op (p - r + 1))) :=
      (X.filtration.subobject_eq_top_iff _).mp htop
    simpa only [FilteredObject.Hom.boundaryRepresentative,
      imageSubobject_iso_comp, FilteredObject.Hom.imageRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

private theorem cycle_isGLB_of_finite {X Y : FilteredObject C ℤᵒᵖ} (f : X ⟶ Y)
    (hY : Y.filtration.IsFinite) (p : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦ f.cycleRepresentative r p)
      (f.kernelRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.kernelRepresentative p ∈ lowerBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf inf_le_right (inf_le_left.trans (kernel_le_pullback f _))
  · change ∀ Z ∈ lowerBounds _, Z ≤ f.kernelRepresentative p
    intro Z hZ
    obtain ⟨_, b, _, hb⟩ := Y.filtration.isFinite_iff_toDecreasing.mp hY
    change Y.subobject (op b) = ⊥ at hb
    let r : ℕ := (b - p).toNat
    have hbot : Y.subobject (op (p + r)) = ⊥ :=
      le_bot_iff.mp ((Y.filtration.antitone (by dsimp [r]; omega)).trans hb.le)
    simpa only [FilteredObject.Hom.cycleRepresentative, hbot,
      pullback_bot_eq_kernel, FilteredObject.Hom.kernelRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

end HasFiniteFiltrations
end FilteredComplex
end CategoryTheory
