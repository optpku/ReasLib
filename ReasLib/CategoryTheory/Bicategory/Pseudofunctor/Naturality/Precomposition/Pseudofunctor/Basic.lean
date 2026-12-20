/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The precomposition pseudofunctor

The strict pseudofunctor induced between pseudofunctor bicategories by
precomposition with a fixed pseudofunctor. Base-facing computation rules live
in `Precomposition.Pseudofunctor.Computations`.
-/

@[expose] public section

universe wA vA uA wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Precomposition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]

/-- Explicit vertical composition in a strong-transformation hom-category, used to keep
the canonical scoped hom-category's universe fixed in the coherence statements below. -/
private def precompHomVcomp
    {F G : Pseudofunctor A D}
    {η θ ι : StrongTrans F G}
    (Γ : StrongTrans.Hom η θ) (Δ : StrongTrans.Hom θ ι) :
    StrongTrans.Hom η ι :=
  StrongTrans.Hom.of (StrongTrans.Modification.vcomp Γ.as Δ.as)

/- Data and axiom audit (mathlib 4.32):

The object, `1`-morphism, `2`-morphism, identity, and composition data of
`precomp` are concrete owners from the preceding layers. The private helpers
supply only `Prop`-valued naturality and bicategorical coherence fields. -/

end Precomposition

end Pseudofunctor

end CategoryTheory
