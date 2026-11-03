/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.FixedRight
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Associativity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Three-ring composition for derived tensor change of rings

@stack 08YU

This leaf owns the aligned-universe functor comparison for a tower of commutative rings.  The
ambient fixed-right model is an explicit parameter: no monoidal structure or model is rebuilt by
typeclass search.  The raw `derivedTensorChangeOfRings` owner remains the source of the
algebra-map notation; this API keeps the ring homomorphisms explicit for reuse.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.DerivedTensor.ChangeOfRings

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [MonoidalCategory (DerivedCategory (ModuleCat C))]

-- Implementation-only syntax shorthands; the public declarations elaborate to the canonical
-- fixed-right tensor and scalar-extension owners.
local notation "DTP" => DerivedCategory.derivedTensorProduct
local notation "Ext" => ModuleCat.derivedExtensionOfScalars

end CategoryTheory.DerivedCategory.DerivedTensor.ChangeOfRings
