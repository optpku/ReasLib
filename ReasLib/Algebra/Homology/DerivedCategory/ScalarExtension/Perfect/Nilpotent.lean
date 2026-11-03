/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative perfectness across a nilpotent base change

@stack 0DJG

This leaf owns the nilpotent-thickening converse to
`DerivedCategory.IsPerfectOver.tensorBaseChange`.  The scalar-extension object is formed by the
explicit left inclusion `A' → A' ⊗[R'] R`; the right tensor-factor algebra structure supplies the
base ring `R`.  Pseudo-coherence reflection and Tor-amplitude reflection remain independently
available from their property owners.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.DerivedCategory.IsPerfectOver.Nilpotent

variable {R' A' R : Type u} [CommRing R'] [CommRing A'] [CommRing R]
variable [Algebra R' A'] [Algebra R' R]
variable [Module.Flat R' A'] [Algebra.FinitePresentation R' A']

/- Proof strategy: split `hK` with `isPerfectOver_iff`; reflect pseudo-coherence through
`DerivedCategory.IsPseudoCoherent.extension_iff`, and reflect finite Tor dimension with
`HasFiniteTorDimension.extension_iff_of_surjective_of_nilpotent_ker`, using the explicit
left-factor tensor base-change object in both comparisons. -/

/- Proof strategy: the forward implication is `of_tensorBaseChange`; for the reverse implication,
identify `tensorBaseChange` with the tensor-product scalar extension and apply
`IsPerfectOver.tensorBaseChange`. -/

end CategoryTheory.DerivedCategory.IsPerfectOver.Nilpotent

end
