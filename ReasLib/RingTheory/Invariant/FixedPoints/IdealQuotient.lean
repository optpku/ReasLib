/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints.Charpoly
public import ReasLib.RingTheory.Invariant.Ideal
public import ReasLib.RingTheory.RingHom.ShiftPower

@[expose] public section

open scoped Pointwise

/-!
# Quotients of fixed-point subrings

This leaf owns the algebraic construction attached to an ideal of a fixed-point subring. The
quotient action itself is delegated to `Ideal.Quotient.action`; this module only supplies the
canonical extension ideal and the induced fixed-points map. Spectrum and residue-field
consequences live in the companion `Spectrum` leaf.
@stack 0H35
-/

universe u v

namespace FixedPoints.Quotient

variable {R : Type u} {G : Type v} [CommRing R] [Group G] [MulSemiringAction G R]

/-- The extension of an ideal of `FixedPoints.subring R G` to the ambient ring `R`. -/
@[stacks 0H35 "fixed-subring ideal extension"]
abbrev ideal (J : Ideal (FixedPoints.subring R G)) : Ideal R :=
  Ideal.map (FixedPoints.subring R G).subtype J

/-- The extension ideal is stable under the whole group action. -/
@[stacks 0H35 "stability of a fixed-subring ideal extension"]
theorem ideal_isStable (J : Ideal (FixedPoints.subring R G)) :
    (ideal J).IsStable G := by
  intro g
  rw [Ideal.pointwise_smul_def, ideal, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ x.2 g

/-- The pointwise form of stability for an extended fixed-subring ideal. -/
@[simp, stacks 0H35 "pointwise stability of a fixed-subring ideal extension"]
theorem ideal_smul (J : Ideal (FixedPoints.subring R G)) (g : G) :
    g • ideal J = ideal J :=
  ideal_isStable J g

end FixedPoints.Quotient
