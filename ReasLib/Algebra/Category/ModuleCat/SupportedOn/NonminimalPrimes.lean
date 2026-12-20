/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding

/-!
# Nonminimal primes and pairs of closed supports

A prime in `T` belongs to `nonminimalPrimes T` when it strictly contains another
prime in `T`. Over a Noetherian ring, the nonminimal primes of a
specialization-stable subset are again stable under specialization.

A support pair `(Z, f)` consists of a closed subset of the prime spectrum and a
ring element. The preorder compares both `Z` and the principal closed set
`V(f)` by inclusion. The full subcategory `SupportPairs T T'` imposes
the containments `Z ⊆ T` and `Z ∩ V(f) ⊆ T'`.
-/

@[expose] public section

open CategoryTheory Set TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The nonminimal points of a subset of a prime spectrum, with minimality measured
inside that subset. -/
def nonminimalPrimes (T : Set (PrimeSpectrum A)) : Set (PrimeSpectrum A) :=
  {p | p ∈ T ∧ ∃ q ∈ T, q ≠ p ∧ q ⤳ p}

/-- Membership in `nonminimalPrimes T` is witnessed by a distinct generalization in `T`. -/
theorem mem_nonminimalPrimes_iff {T : Set (PrimeSpectrum A)} {p : PrimeSpectrum A} :
    p ∈ nonminimalPrimes T ↔ p ∈ T ∧ ∃ q ∈ T, q ≠ p ∧ q ⤳ p := Iff.rfl

/-- The nonminimal points of `T` form a subset of `T`. -/
theorem nonminimalPrimes_subset (T : Set (PrimeSpectrum A)) : nonminimalPrimes T ⊆ T :=
  fun _ hp ↦ hp.1

/-- The closed subset `V(f)` of `Spec(A)`, bundled as an object of `Closeds`. -/
def principalClosed (f : A) : Closeds (PrimeSpectrum A) :=
  ⟨PrimeSpectrum.zeroLocus ({f} : Set A), PrimeSpectrum.isClosed_zeroLocus _⟩

/-- The set underlying `principalClosed f` is `V(f)`. -/
theorem coe_principalClosed (f : A) :
    (principalClosed f : Set (PrimeSpectrum A)) =
      PrimeSpectrum.zeroLocus ({f} : Set A) := rfl

/-- A closed subset `Z ⊆ Spec(A)` together with an element `f : A`. -/
def SupportPair (A : Type u) [CommRing A] := Closeds (PrimeSpectrum A) × A

/-- Construct a support pair from a closed subset and an element. -/
def SupportPair.mk (Z : Closeds (PrimeSpectrum A)) (f : A) : SupportPair A := (Z, f)

/-- The closed support `Z` belonging to a support pair `(Z, f)`. -/
def SupportPair.closed (x : SupportPair A) : Closeds (PrimeSpectrum A) := x.1

/-- The element `f` belonging to a support pair `(Z, f)`. -/
def SupportPair.element (x : SupportPair A) : A := x.2

/-- The order key records a pair's closed support and its principal closed subset. -/
def SupportPair.orderKey (x : SupportPair A) :
    Closeds (PrimeSpectrum A) × Closeds (PrimeSpectrum A) :=
  (x.closed, principalClosed x.element)

/-- Support pairs are ordered by simultaneous inclusion of their two closed supports. -/
instance supportPairPreorder : Preorder (SupportPair A) := Preorder.lift SupportPair.orderKey

/-- The full subcategory of pairs `(Z, f)` satisfying `Z ⊆ T` and `Z ∩ V(f) ⊆ T'`. -/
abbrev SupportPairs (T T' : Set (PrimeSpectrum A)) :=
  ObjectProperty.FullSubcategory (fun x : SupportPair A ↦
    (x.closed : Set (PrimeSpectrum A)) ⊆ T ∧
      (x.closed : Set (PrimeSpectrum A)) ∩ (principalClosed x.element : Set _) ⊆ T')

/-- Construct an admissible support pair from a closed subset and an element. -/
def SupportPairs.mk {T T' : Set (PrimeSpectrum A)} (Z : Closeds (PrimeSpectrum A))
    (f : A) (hZ : (Z : Set (PrimeSpectrum A)) ⊆ T)
    (h_inter : (Z : Set (PrimeSpectrum A)) ∩ (principalClosed f : Set _) ⊆ T') :
    SupportPairs T T' :=
  ⟨SupportPair.mk Z f, hZ, h_inter⟩

/-- The closed support belonging to an admissible pair. -/
def SupportPairs.closed {T T' : Set (PrimeSpectrum A)} (x : SupportPairs T T') :
    Closeds (PrimeSpectrum A) :=
  x.obj.closed

/-- The element belonging to an admissible pair. -/
def SupportPairs.element {T T' : Set (PrimeSpectrum A)} (x : SupportPairs T T') : A :=
  x.obj.element

/-- The intersection `Z ∩ V(f)` belonging to an admissible pair `(Z, f)`. -/
def SupportPairs.intersection {T T' : Set (PrimeSpectrum A)} (x : SupportPairs T T') :
    Set (PrimeSpectrum A) :=
  (x.closed : Set (PrimeSpectrum A)) ∩ (principalClosed x.element : Set _)

/-- The defining containment `Z ∩ V(f) ⊆ T'` of an admissible pair. -/
theorem SupportPairs.intersection_subset {T T' : Set (PrimeSpectrum A)}
    (x : SupportPairs T T') : x.intersection ⊆ T' := x.property.2

/-- The nonminimal points of a specialization-stable subset remain stable under specialization. -/
theorem nonminimalPrimes_stable [IsNoetherianRing A] (T : Set (PrimeSpectrum A))
    (hT : StableUnderSpecialization T) :
    StableUnderSpecialization (nonminimalPrimes T) := by
  intro p r hpr hp
  obtain ⟨hpT, q, hqT, hqp, hqp_spec⟩ := hp
  refine ⟨hT hpr hpT, q, hqT, ?_, hqp_spec.trans hpr⟩
  intro hqr
  apply hqp
  apply le_antisymm
  · exact (PrimeSpectrum.le_iff_specializes q p).mpr hqp_spec
  · exact (PrimeSpectrum.le_iff_specializes p q).mpr (by simpa only [hqr] using hpr)

end CategoryTheory.ModuleCat.SupportedOn
