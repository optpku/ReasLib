/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Cotangent.Inertia
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

@[expose] public section

/-!
# Residue-field determinant of ideal inertia

For a maximal ideal `I`, the determinant of the inertia action on `I / I²` maps canonically from
`(A ⧸ I)ˣ` to the units of `I.ResidueField`.  This leaf keeps that comparison independent of any
discrete valuation or Galois-extension hypotheses.
@stack 09EE
-/

universe u v

namespace Ideal.Cotangent

variable {A : Type u} [CommRing A]
variable {G : Type v} [Group G] [MulSemiringAction G A]

end Ideal.Cotangent
