/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification

@[expose] public section

/-!
# Residue Degrees of Discrete Valuation Ring Extensions

This module gives the extension-level residue degree and bridges it to the
canonical inertia degree of maximal ideals.

@stack 09E4
@stack 0BJ6
-/

universe u v

open Ideal IsLocalRing

namespace IsExtensionOfDiscreteValuationRings

section

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B]

/-- Definition 15.112.1 (4): the residue degree of a finite extension of discrete valuation
rings. -/
@[stacks 09E4 "residue degree"]
noncomputable def residueDegree [IsExtensionOfDiscreteValuationRings A B]
    [FiniteDimensional (ResidueField A) (ResidueField B)] : ℕ :=
  Module.finrank (ResidueField A) (ResidueField B)

-- Proof strategy: unfold `residueDegree`, use that the two maximal ideals form the canonical
-- lying-over pair of the local algebra map, and apply `Ideal.inertiaDeg'_eq_inertiaDeg` together
-- with the residue-field/fraction-field identification for maximal-ideal quotients.

-- Proof strategy: unfold `residueDegree`; the right-hand side is its defining expression.

-- Proof strategy: apply `Ideal.span_le`; the image of the sole generator belongs to the target
-- principal ideal by `Ideal.subset_span`, and `Ideal.mem_comap` translates this membership back.

-- Proof strategy: rewrite the source ideal with `hπ.maximalIdeal_eq`; weak unramifiedness and
-- `WeaklyUnramified.map_maximalIdeal_eq` identify the target principal ideal with
-- `maximalIdeal B`. Transport the assumed residue-field separability across the canonical
-- quotient-to-residue-field algebra equivalences.

end

end IsExtensionOfDiscreteValuationRings
