/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complete
public import ReasLib.CategoryTheory.Filtration.Complex.Cohomology
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Complex.Representatives
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.LimitStages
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

open CategoryTheory CategoryTheory.Limits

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
existence is assumed in Stacks 012Q.  By `DecreasingFilteredObject.Hom.LimitRepresentatives.eq` such a
package is unique when it exists. -/
@[stacks 012Q "explicit eventual cycle and boundary representatives of a filtered complex"]
structure LimitRepresentatives (K : FilteredComplex C) where
  /-- The eventual boundary representatives of the differential entering degree `n`. -/
  boundary : ∀ n : ℤ, DecreasingFilteredObject.Hom.LimitRepresentatives (K.d (n - 1) n)
  /-- The eventual cycle representatives of the differential leaving degree `n`. -/
  cycle : ∀ n : ℤ, DecreasingFilteredObject.Hom.LimitRepresentatives (K.d n (n + 1))

namespace IsWeakAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end IsWeakAlong

namespace IsWeak

end IsWeak

namespace AbutsAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end AbutsAlong

namespace Abuts

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

end Abuts

namespace ConvergesAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

end ConvergesAlong

namespace Converges

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

end Converges

end Cohomology.Convergence

namespace HasFiniteFiltrations

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

private theorem kernel_le_pullback {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (Z : Subobject Y.obj) :
    kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj Z := by
  apply Subobject.le_of_factors
  rw [pullback_factors_iff, Subobject.factors_iff]
  exact ⟨0, zero_comp.trans (kernelSubobject_arrow_comp f.hom).symm⟩

private theorem pullback_bot_eq_kernel {X Y : DecreasingFilteredObject C} (f : X ⟶ Y) :
    (Subobject.pullback f.hom).obj ⊥ = kernelSubobject f.hom := by
  apply le_antisymm
  · show (Subobject.pullback f.hom).obj ⊥ ≤ kernelSubobject f.hom
    apply le_kernelSubobject
    rw [← (Subobject.isPullback f.hom ⊥).w, Subobject.bot_arrow, comp_zero]
  · show kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj ⊥
    exact kernel_le_pullback f ⊥

private theorem boundary_isLUB_of_finite {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (hX : X.IsFinite) (p : ℤ) :
    IsLUB (Set.range fun r : ℕ ↦ f.boundaryRepresentative r p)
      (f.imageRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.imageRepresentative p ∈ upperBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf (inf_le_right.trans (imageSubobject_comp_le _ _)) inf_le_left
  · change ∀ Z ∈ upperBounds _, f.imageRepresentative p ≤ Z
    intro Z hZ
    obtain ⟨a, _, ha, _⟩ := hX
    let r : ℕ := (p + 1 - a).toNat
    have htop : X.filtration.stage (p - r + 1) = ⊤ :=
      top_unique (ha ▸ X.filtration.antitone (by dsimp [r]; omega))
    haveI : IsIso (X.filtration.stage (p - r + 1)).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 htop
    simpa only [DecreasingFilteredObject.Hom.boundaryRepresentative,
      imageSubobject_iso_comp, DecreasingFilteredObject.Hom.imageRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

private theorem cycle_isGLB_of_finite {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (hY : Y.IsFinite) (p : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦ f.cycleRepresentative r p)
      (f.kernelRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.kernelRepresentative p ∈ lowerBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf inf_le_right (inf_le_left.trans (kernel_le_pullback f _))
  · change ∀ Z ∈ lowerBounds _, Z ≤ f.kernelRepresentative p
    intro Z hZ
    obtain ⟨_, b, _, hb⟩ := hY
    let r : ℕ := (b - p).toNat
    have hbot : Y.filtration.stage (p + r) = ⊥ :=
      le_bot_iff.mp ((Y.filtration.antitone (by dsimp [r]; omega)).trans hb.le)
    simpa only [DecreasingFilteredObject.Hom.cycleRepresentative, hbot,
      pullback_bot_eq_kernel, DecreasingFilteredObject.Hom.kernelRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

end HasFiniteFiltrations
end FilteredComplex
end CategoryTheory
