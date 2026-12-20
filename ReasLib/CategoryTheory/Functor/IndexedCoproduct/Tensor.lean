/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedCoproduct
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Tensor products of indexed coproducts

This file isolates the Fubini existence API for indexed coproduct functors.  A coproduct indexed
by a pointwise product exists whenever the corresponding iterated indexed coproduct exists.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe w i d v u

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

namespace HasIndexedCoprod

/-- An iterated indexed coproduct supplies the indexed coproduct whose index functor is the
pointwise tensor product.  This is the canonical fixed-functor orientation of coproduct Fubini:
`V` is the inner index and `U` is the outer index. -/
@[stacks 017L "Fubini existence for indexed coproducts"]
instance (priority := 40) tensor
    (U V : Dᵒᵖ ⥤ Type w) (X : Dᵒᵖ ⥤ C)
    [HasIndexedCoprod V X] [HasIndexedCoprod U (indexedCoprod V X)] :
    HasIndexedCoprod (U ⊗ V) X :=
  ⟨fun Delta ↦
    @hasCoproduct_of_equiv_of_iso
      ((U ⊗ V).obj Delta) (Σ _ : U.obj Delta, V.obj Delta) C _
      (fun _ : Σ _ : U.obj Delta, V.obj Delta ↦ X.obj Delta)
      (fun _ : (U ⊗ V).obj Delta ↦ X.obj Delta)
      (by
        have hasSigma (f : U.obj Delta → Type w) (g : (i : U.obj Delta) → f i → C)
            [∀ i, HasCoproduct (g i)] [HasCoproduct (fun i ↦ ∐ g i)] :
            HasCoproduct (fun p : Σ i, f i ↦ g p.1 p.2) := inferInstance
        exact @hasSigma
          (fun _ : U.obj Delta ↦ V.obj Delta)
          (fun _ _ ↦ X.obj Delta)
          (fun _ ↦ HasIndexedCoprod.hasCoproduct (U := V) (V := X) Delta)
          (HasIndexedCoprod.hasCoproduct
            (U := U) (V := indexedCoprod V X) Delta))
      (Equiv.sigmaEquivProd (U.obj Delta) (V.obj Delta)).symm
      (fun _ ↦ Iso.refl _)⟩

end HasIndexedCoprod

namespace HasIndexedCoprods

/-- Uniform indexed coproducts by `U` and `V` construct uniform indexed coproducts by `U ⊗ V`.
This is an explicit constructor rather than an instance so fixed goals have one Fubini path. -/
@[stacks 017L "uniform Fubini existence for indexed coproducts"]
abbrev tensor (U V : Dᵒᵖ ⥤ Type w) (C : Type u) [Category.{v} C]
    [HasIndexedCoprods U C] [HasIndexedCoprods V C] :
    HasIndexedCoprods (U ⊗ V) C :=
  ⟨fun X ↦ HasIndexedCoprod.tensor U V X⟩

end HasIndexedCoprods

namespace indexedCoprod

variable (U V : Dᵒᵖ ⥤ Type w) (X : Dᵒᵖ ⥤ C)
variable [HasIndexedCoprod V X] [HasIndexedCoprod U (indexedCoprod V X)]

/-- The degreewise Fubini map from the coproduct indexed by `U ⊗ V` to the iterated indexed
coproduct, with `V` as the inner index. -/
@[stacks 017L "indexed-coproduct Fubini component"]
def tensorToIteratedApp (Delta : Dᵒᵖ) :
    (indexedCoprod (U ⊗ V) X).obj Delta ⟶
      (indexedCoprod U (indexedCoprod V X)).obj Delta :=
  Sigma.desc fun uv ↦
    Sigma.ι (fun _ : V.obj Delta ↦ X.obj Delta) uv.2 ≫
      Sigma.ι (fun _ : U.obj Delta ↦ (indexedCoprod V X).obj Delta) uv.1

/-- The degreewise Fubini map from an iterated indexed coproduct to the coproduct indexed by
`U ⊗ V`. -/
@[stacks 017L "inverse indexed-coproduct Fubini component"]
def iteratedToTensorApp (Delta : Dᵒᵖ) :
    (indexedCoprod U (indexedCoprod V X)).obj Delta ⟶
      (indexedCoprod (U ⊗ V) X).obj Delta :=
  Sigma.desc fun u ↦
    Sigma.desc fun v ↦
      Sigma.ι (fun _ : (U ⊗ V).obj Delta ↦ X.obj Delta) (u, v)

end indexedCoprod

end CategoryTheory.Functor
