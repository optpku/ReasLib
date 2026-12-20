/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.FieldTheory.PBasis
public import Mathlib.RingTheory.Kaehler.Basic
import ReasLib.FieldTheory.Frobenius.Derivation
import ReasLib.RingTheory.Kaehler.Dual
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kähler criteria for p-bases

@stack 07P2

The differential family is named data, and the canonical `Module.Basis.mk` construction is exposed
without hiding a chosen carrier or representative.  The characterization laws remain
proposition-valued.
-/

@[expose] public section

universe u v w

namespace FieldExtension.PBasis

open KaehlerDifferential

section DifferentialFamily

variable (k : Type u) {K : Type v} [Field k] [Field K] [Algebra k K]
variable {ι : Type w}

/-- The family of universal differentials attached to a family of elements of `K`. -/
@[stacks 07P2 "universal differential family of a p-basis candidate"]
noncomputable abbrev differentials (x : ι → K) : ι → Ω[K⁄k] := D k K ∘ x

end DifferentialFamily

section IndependenceCriterion

variable (p : ℕ) (k : Type u) {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: combine `isIndependent_iff_dual_derivations` with
`KaehlerDifferential.linearIndependent_iff_dual_derivations`, which identifies the same dual
derivation family with linear independence of the universal differentials. -/

end IndependenceCriterion

section IndependentAPI

variable {p : ℕ} {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: apply the forward direction of `isIndependent_iff_differentials`. -/

/- Proof strategy: apply the reverse direction of `isIndependent_iff_differentials`. -/

end IndependentAPI

section BasisAPI

variable {p : ℕ} {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: apply `hx.independent.linearIndependent_differentials`.  This proof unit is
independent of the full p-basis characterization below. -/

/- Proof strategy: apply the forward direction of
`FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top` to `hx.adjoin_eq_top`. -/

/- Proof strategy: combine `IsIndependent.of_linearIndependent_differentials hlin` with
`FieldExtension.Frobenius.Kaehler.adjoin_eq_top_of_span_eq_top x hspan` in the defining
conjunction for `IsBasis`. -/

end BasisAPI

section BasisCriterion

variable (p : ℕ) (k : Type u) {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: combine `isIndependent_iff_differentials` with
`FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top`. -/

end BasisCriterion

end FieldExtension.PBasis
