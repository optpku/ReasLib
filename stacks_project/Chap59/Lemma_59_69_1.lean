/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.Curve
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AssociatedModule
open AlgebraicGeometry.RelativePicard
open SheafOfModules.RingedSite

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] 
variable (n : ℕ)
variable (h_pos : 0 < n) (h_n : IsUnit (n : k))
variable (q : ℕ) (hq : 3 ≤ q)

/- Lemma 59.69.1 (1): for a smooth projective curve over an algebraically closed field and an
invertible positive integer `n`, degree-zero étale cohomology with coefficients in `μₙ` is
identified with the additive presentation of `rootsOfUnity n k`. -/

/- Lemma 59.69.1 (2): in degree one, étale cohomology with coefficients in `μₙ` is identified
with the `n`-torsion of the degree-zero Picard subgroup. -/

/- Lemma 59.69.1 (3): the second étale cohomology group with coefficients in `μₙ` is identified
with `ZMod n`. -/

/- Lemma 59.69.1 (4): étale cohomology with coefficients in `μₙ` vanishes in every degree at
least three. -/

/- Lemma 59.69.1 (5): after identifying `μₙ` with the constant coefficient sheaf, degree-zero
étale cohomology is noncanonically identified with `ZMod n`. -/

/- Lemma 59.69.1 (6): degree-one étale cohomology with constant `ZMod n` coefficients is
noncanonically identified with `(ZMod n)^(2g)`. -/

/- Lemma 59.69.1 (7): second étale cohomology with constant `ZMod n` coefficients is
noncanonically identified with `ZMod n`. -/

/- Lemma 59.69.1 (8): étale cohomology with constant `ZMod n` coefficients vanishes in every
degree at least three. -/

end

end
