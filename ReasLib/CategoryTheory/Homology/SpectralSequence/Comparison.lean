/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Comparison Properties of Spectral Sequences

This module records representation-independent properties of morphisms of spectral sequences.
They apply to arbitrary page shapes and starting pages, independently of any construction of a
spectral sequence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace SpectralSequence.Hom

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A morphism of spectral sequences is an isomorphism from page `r` onward when every entry of
every defined page at least `r` is mapped isomorphically.  The single proof `hr` records that
the initial page belongs to the spectral sequence, so consumers do not repeat lower-bound proofs
at every later page. -/
@[stacks 011O "isomorphism from a spectral-sequence page onward"]
def IsIsoFrom {E E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (r : ℤ) (hr : r₀ ≤ r) : Prop :=
  ∀ (s : ℤ) (hrs : r ≤ s) (pq : κ),
    IsIso ((f.hom s (hr.trans hrs)).f pq)

end SpectralSequence.Hom

end CategoryTheory
