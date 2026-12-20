/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Core stage base change for directed algebra approximations

This leaf owns the tensor-product carrier, transition algebra maps, and
computation laws for a directed ring-hom approximation.  Surjectivity,
bijectivity, and localization properties are kept in companion property
leaves.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/-
The algebra and scalar-tower instances below are deliberately local: they are
induced by a chosen stage map and are not canonical ambient instances for the
underlying rings.  Registering them globally would make typeclass search
ambiguous.  `baseChange` packages the resulting carrier so consumers do not
need to rebuild these pins.
-/

/-- The tensor-product source of the canonical map from a stage `i` to a later
stage `j`. -/
@[stacks 00R0 "directed ring-hom approximation base change"]
abbrev baseChange (A : Hom f) {i j : A.index} (h : i ≤ j) : Type _ :=
  let _ : Algebra (A.source i) (A.target i) := (A.map i).toAlgebra
  let _ : Algebra (A.source i) (A.source j) := (A.sourceMap i j h).toAlgebra
  A.target i ⊗[A.source i] A.source j

end Ring.DirectLimit.Algebra.Approximation.Hom
