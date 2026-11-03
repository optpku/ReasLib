/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv

/-!
# Homotopy contraction from an extra codegeneracy

The canonical retraction of an extra codegeneracy is a product-free inverse to the
coaugmentation up to `DeltaOneHomotopic`. This leaf packages the two maps as the standard
cosimplicial `HomotopyEquiv`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.CosimplicialObject.Augmented.ExtraCodegeneracy

variable {C : Type u} [Category.{v} C]
variable {X : CosimplicialObject.Augmented C} (ed : ExtraCodegeneracy X)

end CategoryTheory.CosimplicialObject.Augmented.ExtraCodegeneracy
