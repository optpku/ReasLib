/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family
public import ReasLib.CategoryTheory.Sites.Sheaf.Types.Colimits
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Coproducts of sheafified representables

This leaf owns the canonical coproduct of the sheafified representables attached
to an indexed family of objects. Finiteness is a property of a family and belongs
in the statements that require it, rather than in the coproduct construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The coproduct of the sheafified representables attached to an indexed family. -/
noncomputable def sheafifiedRepresentableCoproduct
    [HasWeakSheafify J (Type (max w u v))]
    (𝒰 : Limits.FormalCoproduct.{w} C) :
    Sheaf J (Type (max w u v)) :=
  ∐ fun i : 𝒰.index ↦ J.uliftSheafifiedRepresentable.{w} (𝒰.obj i)

section DisjointCover

variable [HasWeakSheafify J (Type (max w u v))]
variable {ι : Type (max w u v)} {X : ι → C} (c : Cofan X)

/-- A cocone gives a local section on each member of the generated covering sieve. -/
def sheafifiedRepresentableCoconeFamily
    (s : Cofan fun i ↦ J.uliftSheafifiedRepresentable.{w} (X i)) :
    Presieve.FamilyOfElements s.pt.obj (Sieve.ofArrows X c.inj).arrows :=
  fun {Y} f hf ↦ s.pt.obj.map (Sieve.ofArrows.h hf).op
    (J.uliftSheafifiedRepresentableHomEquiv s.pt _ (s.inj (Sieve.ofArrows.i hf)))

end DisjointCover

section Constant

variable [HasWeakSheafify J (Type (max w u v))]
variable {T : C} (hT : IsTerminal T) (I : Type (max w u v))

/-- The constant sheaf is the coproduct of copies of the terminal representable,
with the `i`th injection specified by the constant section with value `i`. -/
def constantSheafCofan : Cofan fun _ : I ↦ J.uliftSheafifiedRepresentable.{w} T :=
  Cofan.mk ((constantSheaf J (Type (max w u v))).obj I) (fun i ↦
    (J.uliftSheafifiedRepresentableHomEquiv _ T).symm
      (((sheafificationAdjunction J (Type (max w u v))).unit.app
        ((Functor.const Cᵒᵖ).obj I)).app (op T) i))

end Constant

end CategoryTheory.GrothendieckTopology
