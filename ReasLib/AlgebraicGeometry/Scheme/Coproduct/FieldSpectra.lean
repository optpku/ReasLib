/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.Subfamily
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphisms into coproducts of spectra of fields
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Coproduct.FieldSpectra

/-- The coproduct of spectra associated to a family of fields. -/
@[stacks 03DP "coproduct field-spectrum family"]
noncomputable abbrev family {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] : Scheme.{v} :=
  ∐ fun i ↦ Spec (CommRingCat.of (k i))

/-- The coproduct of field spectra over the indices in `J`. -/
@[stacks 03DP "coproduct field-spectrum subfamily"]
noncomputable abbrev subfamily {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) : Scheme.{v} :=
  Coproduct.subfamily (fun i ↦ Spec (CommRingCat.of (k i))) J

/-- The canonical inclusion of a subfamily of field spectra. -/
@[stacks 03DP "coproduct field-spectrum inclusion"]
noncomputable abbrev inclusion {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    subfamily k J ⟶ family k :=
  Coproduct.inclusion (fun i ↦ Spec (CommRingCat.of (k i))) J

/-- The field-spectrum summands met by a morphism into their coproduct. -/
@[stacks 03DP "support in a coproduct of field spectra"]
def support {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) : Set ι :=
  Coproduct.support (fun i ↦ Spec (CommRingCat.of (k i))) f

/- The target-free companion is kept separate from the over-category statement so downstream
arguments can consume an ordinary scheme isomorphism without unpacking its map to `family k`. -/

end AlgebraicGeometry.Scheme.Coproduct.FieldSpectra
