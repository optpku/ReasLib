/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Spectrum/Prime/Topology.lean
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
import ReasLib.Tactic.StacksAttribute

@[expose] public section

/-! # Principal basic opens, units and zero loci
-/

universe u v

namespace PrimeSpectrum

variable {R : Type u} [CommSemiring R]

/-- A point outside a zero locus lies in a principal basic open defined by an
element of the defining set, and that basic open is disjoint from the zero
locus. -/
@[stacks 00E0 "14"]
theorem exists_basicOpen_disjoint_zeroLocus_of_not_mem
    (T : Set R) (p : PrimeSpectrum R) (hp : p ∉ zeroLocus T) :
    ∃ f ∈ T, p ∈ basicOpen f ∧
      Disjoint (basicOpen f : Set (PrimeSpectrum R)) (zeroLocus T) := by
  rw [PrimeSpectrum.mem_zeroLocus] at hp
  obtain ⟨f, hfT, hfp⟩ := Set.not_subset.mp hp
  refine ⟨f, hfT, hfp, Set.disjoint_left.2 ?_⟩
  intro q hqf hqT
  exact hqf ((PrimeSpectrum.mem_zeroLocus q T).mp hqT hfT)

/-- The union of the principal basic opens defined by a family is the
complement of the zero locus of its range. -/
@[stacks 00E0 "16"]
theorem iUnion_basicOpen_eq_compl_zeroLocus_range
    {ι : Sort v} (f : ι → R) :
    (⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R))) =
      (zeroLocus (Set.range f))ᶜ := by
  classical
  ext p
  simp [PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]

/-- A principal basic open is the whole prime spectrum exactly when its
defining element is a unit. -/
@[stacks 00E0 "17"]
theorem basicOpen_eq_top_iff (f : R) :
    basicOpen f = ⊤ ↔ IsUnit f := by
  rw [← Ideal.span_singleton_eq_top, ← zeroLocus_empty_iff_eq_top, zeroLocus_span,
    ← TopologicalSpace.Opens.coe_eq_univ, basicOpen_eq_zeroLocus_compl, Set.compl_univ_iff]

/-- Multiplying the defining element by a unit does not change its principal
basic open. -/
@[stacks 00E0 "13", ega "I 1.1.9" "last clause"]
theorem basicOpen_mul_of_isUnit {u : R} (hu : IsUnit u) (f : R) :
    basicOpen (u * f) = basicOpen f := by
  rw [basicOpen_mul, (basicOpen_eq_top_iff u).mpr hu, top_inf_eq]

/-- If every principal basic open is closed, then every compact open subset of the prime
spectrum is closed.  This is the spectrum-specific bridge from the basic-open basis to the
canonical spectral-space separation criteria. -/
@[stacks 04MG "closed compact opens from principal basic opens"]
theorem isClosed_compactOpen_of_basicOpen
    (hbasic : ∀ f : R, IsClosed ((basicOpen f : Set (PrimeSpectrum R))))
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hUcompact : IsCompact U) :
    IsClosed U := by
  obtain ⟨s, hs, hUs⟩ :=
    eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (fun f : R => (basicOpen f : Set (PrimeSpectrum R)))
      PrimeSpectrum.isTopologicalBasis_basic_opens U hUcompact hU
  rw [hUs]
  exact hs.isClosed_biUnion fun f _ => hbasic f

end PrimeSpectrum
