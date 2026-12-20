/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Bounded Cohomological Spectral Sequences

@stack 0BDU
@stack 0BDV

This file contains regularity, coregularity, and boundedness conditions for a cohomological
spectral sequence.  These conditions depend only on the spectral sequence itself.  The cycle and
boundary stabilization criteria use the page-filtration owner after reindexing an arbitrary
initial page as page one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

namespace Page
namespace One

/-- Forgetting the zeroth page views a cohomological spectral sequence starting at zero as the
same spectral sequence starting at page one. -/
@[stacks 0BDU "page-one presentation"]
abbrev ofZero (E : CohomologicalSpectralSequence C 0) :
    SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  SpectralSequence.Page.One.ofZero E

end One

namespace Initial

/-- The support of the initial page on the antidiagonal of total degree `n`. -/
@[stacks 0BDU "initial-page antidiagonal support"]
def antidiagonalSupport (E : CohomologicalSpectralSequence C r₀) (n : ℤ) : Set ℤ :=
  {p : ℤ | ¬ IsZero ((E.page r₀).X (p, n - p))}

end Initial
end Page

namespace Page.One

end Page.One

/-- A cohomological spectral sequence is regular when every outgoing differential eventually
vanishes at every bidegree. -/
@[stacks 0BDU]
def IsRegular (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    (E.page r).d (p, q) (p + r, q - r + 1) = 0

/-- A cohomological spectral sequence is coregular when every incoming differential eventually
vanishes at every bidegree. -/
@[stacks 0BDU]
def IsCoregular (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ p q : ℤ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    (E.page r).d (p - r, q + r - 1) (p, q) = 0

/-- A cohomological spectral sequence is bounded when every initial-page antidiagonal has finite
support. -/
@[stacks 0BDU]
def IsBounded (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, (Page.Initial.antidiagonalSupport E n).Finite

/-- A cohomological spectral sequence is bounded below when, on every initial-page antidiagonal,
the entries vanish for all sufficiently large first indices. -/
@[stacks 0BDU]
def IsBoundedBelow (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, ∃ b : ℤ, ∀ ⦃p : ℤ⦄, b ≤ p → IsZero ((E.page r₀).X (p, n - p))

/-- A cohomological spectral sequence is bounded above when, on every initial-page antidiagonal,
the entries vanish for all sufficiently small first indices. -/
@[stacks 0BDU]
def IsBoundedAbove (E : CohomologicalSpectralSequence C r₀) : Prop :=
  ∀ n : ℤ, ∃ b : ℤ, ∀ ⦃p : ℤ⦄, p ≤ b → IsZero ((E.page r₀).X (p, n - p))

namespace IsBounded

end IsBounded

section StartsAtZero

end StartsAtZero

end CohomologicalSpectralSequence
end CategoryTheory
