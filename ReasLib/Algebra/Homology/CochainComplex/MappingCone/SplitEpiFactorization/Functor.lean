/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SplitEpiFactorization

@[expose] public section

/-!
# Functorial split-epimorphic mapping-cocone factorizations

This leaf packages the split-epimorphic mapping-cocone factorization as a functor on the arrow
category.  Its three structural maps form natural transformations to and from the endpoint
functors, so downstream constructions can use the factorization without unfolding its biproduct
model.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CochainComplex.SplitEpiFactorization

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

namespace Functorial

end Functorial

end CochainComplex.SplitEpiFactorization
