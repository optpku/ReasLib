/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Presentation
public import ReasLib.RingTheory.MvPolynomial.EventualPrincipal

/-!
# Hilbert functions of one-dimensional local rings

This file owns the residue-field Hilbert function, the relation ideal of a
two-generator associated-graded presentation, and the embedding-dimension-two
consequences for that Hilbert function.
-/

@[expose] public section

noncomputable section

universe u

open Filter MvPolynomial

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The relation ideal is the kernel of the polynomial presentation map
determined by a two-element family in the maximal ideal. -/
def associatedGradedRelIdeal (x : Fin 2 → maximalIdeal A) :
    Ideal (MvPolynomial (Fin 2) (ResidueField A)) :=
  RingHom.ker (Ideal.AssociatedGraded.Presentation.map x)

/-- Membership in the relation ideal is equivalent to vanishing under the
associated-graded polynomial presentation map. -/
theorem mem_associatedGradedRelIdeal (x : Fin 2 → maximalIdeal A)
    (p : MvPolynomial (Fin 2) (ResidueField A)) :
    p ∈ associatedGradedRelIdeal x ↔
      Ideal.AssociatedGraded.Presentation.map x p = 0 := Iff.rfl

end IsLocalRing
