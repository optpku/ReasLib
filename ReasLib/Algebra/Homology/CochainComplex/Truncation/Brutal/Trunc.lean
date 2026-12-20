/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal

/-!
# The brutal tower in the `stupidTrunc` model

This leaf transports the canonical stupid-filtration tower across
`Brutal.Stage.truncIso`.  It gives applications that already use mathlib's
`HomologicalComplex.stupidTrunc` an explicit stage, transition, inclusion,
diagram, and cocone API without reconstructing components by hand.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The `n`th brutal stage in mathlib's `stupidTrunc` model. -/
@[stacks 0D8Z]
noncomputable abbrev obj (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  K.stupidTrunc (embeddingUpIntGE (-(n : ℤ)))

/-- A cochain map induces the termwise map between its `stupidTrunc` stages. -/
noncomputable abbrev mapApp {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    obj K n ⟶ obj L n :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntGE (-(n : ℤ)))

end CategoryTheory.CochainComplex.Brutal.Trunc
