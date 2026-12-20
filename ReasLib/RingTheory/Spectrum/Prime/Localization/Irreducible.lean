/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Irreducible closed subsets through a localized prime

This leaf packages the canonical order isomorphisms behind the two
correspondences of Lemma 10.26.3. The data is built from Mathlib's spectrum,
irreducible-closed, and minimal-prime order isomorphisms; only the order-law
transport remains proof debt.

@stack 00ET
-/

@[expose] public section

noncomputable section

open TopologicalSpace

universe u

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

namespace LocalizationIrreducible

/-- Exchange the order of two nested subtype predicates. -/
def swapSubtypeTo
    {α : Type*} (P Q : α → Prop)
    (x : {x : {a // P a} // Q x.1}) : {x : {a // Q a} // P x.1} :=
  ⟨⟨x.1.1, x.2⟩, x.1.2⟩

/-- Exchange two nested subtype predicates in the reverse direction. -/
def swapSubtypeFrom
    {α : Type*} (P Q : α → Prop)
    (x : {x : {a // Q a} // P x.1}) : {x : {a // P a} // Q x.1} :=
  ⟨⟨x.1.1, x.2⟩, x.1.2⟩

end LocalizationIrreducible

namespace LocalizationIrreducible

/-- View an irreducible component as an irreducible closed subset carrying
its component-membership proof. -/
noncomputable def irreducibleComponentToClosed
    {X : Type*} [TopologicalSpace X] (Z : irreducibleComponents X) :
    {W : IrreducibleCloseds X // (W : Set X) ∈ irreducibleComponents X} :=
  ⟨⟨Z.1, Z.2.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩, Z.2⟩

/-- Forget the bundled irreducible-closed structure on an irreducible
component. -/
def irreducibleClosedToComponent
    {X : Type*} [TopologicalSpace X]
    (Z : {W : IrreducibleCloseds X // (W : Set X) ∈ irreducibleComponents X}) :
    irreducibleComponents X :=
  ⟨(Z.1 : Set X), Z.2⟩

end LocalizationIrreducible

end PrimeSpectrum
