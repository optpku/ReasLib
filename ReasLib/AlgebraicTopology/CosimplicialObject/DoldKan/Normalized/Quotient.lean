/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Degenerate
public import ReasLib.CategoryTheory.NatTrans.Arrow

/-!
# Normalized cochain complexes of cosimplicial objects

The source-facing normalized cochain complex is the cokernel of the degenerate inclusion.  The
transported normalized Moore complex supplies a comparison model and the resulting Dold--Kan
equivalence, but is not used to replace the quotient definition.

@stack 019I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

section Complement

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]

namespace normalizedCochainComplex

end normalizedCochainComplex

end Complement

section Quotient

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]
  [hC : HasCokernels (CochainComplex A ℕ)]

namespace normalizedCochainComplex

/- The inclusion API below belongs to the quotient itself; it does not depend on a Moore model. -/

namespace ι

end ι

namespace π

end π

end normalizedCochainComplex

end Quotient

end CategoryTheory.CosimplicialObject
