/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]
variable (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
variable  (r s : ℤ)

#check (CompositionSpace X Y Z :
  SchemeOverField k)

#check (compositionProjection X Y Z :
  CompositionSpace X Y Z ⟶ X ⨯ Z)

end AlgebraicGeometry.Correspondence
