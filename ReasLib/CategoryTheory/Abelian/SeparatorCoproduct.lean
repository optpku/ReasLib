/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.Cardinal.Basic
public import ReasLib.CategoryTheory.Subobject.Image

/-!
# Coproduct Presentations from Proper-Subobject Tests

This leaf turns the standard test that every proper subobject misses a map from
`U` into an epimorphic presentation by a coproduct of copies of `U`.  The
assumption is deliberately stated directly, so users may supply a separator,
a generating family, or another source of the test without imposing a chosen
generator API.
-/

@[expose] public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {U M : C}

/-- The coproduct map obtained by choosing, for every proper subobject of `M`, a map from `U`
which does not factor through it. -/
noncomputable def coproductMapOfProperSubobjectTest
    [HasCoproduct fun _ : Subobject M ↦ U]
    (hU : ∀ (N : Subobject M), N ≠ ⊤ → ∃ f : U ⟶ M, ¬ N.Factors f) :
    (∐ fun _ : Subobject M ↦ U) ⟶ M :=
  Sigma.desc fun N ↦
    @dite (U ⟶ M) (N = ⊤) (Classical.propDecidable _)
      (fun _ ↦ 0)
      (fun hN ↦ Classical.choose (hU N hN))

/-- The coproduct map obtained from a proper-subobject test after shrinking the subobject
lattice to a chosen small model. -/
noncomputable def coproductMapOfProperSubobjectTestShrink
    [Small.{w} (Subobject M)]
    [HasCoproduct fun _ : Shrink.{w} (Subobject M) ↦ U]
    (hU : ∀ (N : Subobject M), N ≠ ⊤ → ∃ f : U ⟶ M, ¬ N.Factors f) :
    (∐ fun _ : Shrink.{w} (Subobject M) ↦ U) ⟶ M :=
  Sigma.desc fun i ↦
    let N : Subobject M := (equivShrink (Subobject M)).symm i
    @dite (U ⟶ M) (N = ⊤) (Classical.propDecidable _)
      (fun _ ↦ 0)
      (fun hN ↦ Classical.choose (hU N hN))

end CategoryTheory
