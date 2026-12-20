/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.ClosedPointFiber.Visible
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Tactic.CrossRefAttribute

/-!
# Splitting free summands from closed-point fibers

This leaf records interpolation of visible fiber classes, codimension control for dependence loci,
and the local free-summand criterion used to split one copy of the base ring.

@stack 0GVA
@stack 0GVB
@stack 0GVC
-/

@[expose] public section

open Order Set TopologicalSpace
open scoped ClosedPointFiber

universe u v

namespace Module

/-- A module has a free direct summand of rank greater than `d` when it splits as a product of a
free module of rank `r > d` and a complementary submodule. -/
@[stacks 0GVC "free summand rank bound"]
def HasFreeSummandRankGT
    (S : Type u) [CommRing S] (P : Type v) [AddCommGroup P] [Module S P]
    (d : ℕ) : Prop :=
  ∃ r : ℕ, d < r ∧
    ∃ C : Submodule S P, Nonempty (P ≃ₗ[S] (Fin r → S) × C)

end Module

namespace Module.ClosedFiber

variable {R : Type u} [CommRing R]
variable {N : Type v} [AddCommGroup N] [Module R N]

local notation "Ω" => closedPoints (PrimeSpectrum R)

-- Proof strategy: lift every visible value to the full quotient fiber, use pairwise comaximality
-- of the distinct maximal ideals and the module Chinese remainder theorem to realize all fiber
-- values by one element of `N`, then project to each visible quotient.

/-- A subset of the closed-point space has irreducible components of codimension at least `k`
when each maximal irreducible closed subset contained in it has coheight at least `k`. -/
@[stacks 0GVB "component codimension bound"]
def irreducibleComponentsCodimAtLeast (k : ℕ) (F : Set Ω) : Prop :=
  ∀ Z : IrreducibleCloseds Ω,
    Maximal (fun Y : IrreducibleCloseds Ω ↦ (Y : Set Ω) ⊆ F) Z →
      (k : ℕ∞) ≤ coheight Z

-- Proof strategy: by Noetherian induction, list the finitely many generic points of dependence
-- components of codimension below `k`. At those points choose visible values outside the current
-- spans, combine them with the prescribed values using interpolation, and take the closed residual
-- dependence locus; the dimension bound excludes all newly retained low-codimension components.

/-- A module has a local free summand of rank greater than `d` at a closed point when its
localization at the corresponding maximal ideal has such a summand. -/
@[stacks 0GVC "local free summand rank bound"]
def HasLocalFreeSummandRankGT (N : Type v) [AddCommGroup N] [Module R N]
    (x : Ω) (d : ℕ) : Prop :=
  Module.HasFreeSummandRankGT (Localization.AtPrime x.1.asIdeal)
    (LocalizedModule.AtPrime x.1.asIdeal N) d

-- Proof strategy: localize the finite presentation at the maximal ideal of `x`; the local
-- free-summand rank criterion is detected by independent residue classes, and
-- `selectedSectionsSplitAfterInverting_iff_linearIndependent` identifies those classes with the
-- visible fiber.

-- Proof strategy: translate the local summand hypotheses to visible dimension bounds, apply the
-- codimension-controlled extension theorem to an initially empty family, and use
-- `topologicalKrullDim Ω = d` to eliminate the final exceptional locus. The resulting globally
-- unimodular section and linear form split `R` from `N`, with the kernel as complement.

-- Proof strategy: convert `hvisible` pointwise with
-- `hasLocalFreeSummandRankGT_iff_finrank_visible`, then apply
-- `existsLinearEquivProdOfLocalFreeSummandRankGT`.

end Module.ClosedFiber
