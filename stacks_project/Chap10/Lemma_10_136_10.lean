/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Localization

@[expose] public section

/-!
# Source-Facing Inverse-Adjoining Charts

@stack 00ST

The reusable principal-chart results live in
`Algebra.Presentation.RelativeGlobal`.  This file retains only the literal
inverse-adjoining quotient form required by Lemma 10.136.10.
-/

open MvPolynomial
open scoped TensorProduct

universe u

section

variable {R : Type u} [CommRing R]
variable {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) R)

-- Local declaration justification (source-local notation): these names keep the inverse-adjoining
-- polynomial presentation readable; the reusable owner is `Algebra.Presentation` in ReasLib.
local notation "PresentedIdeal" =>
  Ideal.span (Set.range f)

local notation "PresentedAlgebra" =>
  MvPolynomial (Fin n) R ⧸ PresentedIdeal

local notation "LocalizedPresentedAlgebra" =>
  fun h : MvPolynomial (Fin n) R ↦
    MvPolynomial (Fin (n + 1)) R ⧸
      Ideal.span
        (Set.range (fun i : Fin c ↦ rename Fin.castSuccEmb (f i)) ∪
          {rename Fin.castSuccEmb h * X (Fin.last n) - 1})

namespace Algebra.Presentation.Naive

end Algebra.Presentation.Naive

end

