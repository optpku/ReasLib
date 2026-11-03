/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Grothendieck.SpectralSequence

/-!
# Čech–injective double complex on a fiberwise simplicial site

In Situation 85.3.3 case B, a cochain complex `I` of abelian sheaves on the total
fiberwise site determines the double complex `A^{p,q} = Γ(C_p, I^q_p)` whose
horizontal differentials are those of `fiberSectionsComplex`. The associated
first-page and abutment functors on `DerivedCategory.Plus` recover
`H^q(C_p, K_p)` and `H^n(C_total, K)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex ComplexShape DerivedCategory ZeroObject
open scoped HomologicalComplex₂

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/- The Čech cochain functor on abelian sheaves on the total fiberwise site preserves
zero morphisms. -/

/- The Čech cochain functor on abelian sheaves on the total fiberwise site is additive. -/

/- The ℕ-indexed cochain of vertical complexes `p ↦ (q ↦ Γ(C_p, I^q_p))`. -/

/- The Čech–injective double complex functor, reindexed from nonnegative Čech degree. -/

/- The double complex `A^{p,q} = Γ(C_p, I^q_p)` of a cochain complex of abelian sheaves. -/

/- Nonnegative columns of `fiberSectionsBicomplex` recover stagewise global sections of `I`. -/

/- Negative Čech columns of `fiberSectionsBicomplex` vanish. -/

/- The functor `G ↦ Hom(ℤ, G)`, equivalently `Γ(C_total, G)` after Yoneda. -/
#check (CategoryTheory.Grothendieck.fiberSectionsTotalFunctor F J :
  Sheaf (topology F J) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max u w})

/- `fiberSectionsTotalFunctor` recovers `fiberSectionsTotal`. -/

/- Global sections of the total fiberwise site, as a Hom functor, preserve zero morphisms. -/

/- The coaugmentation source `Γ(C_total, I^•)` as a cochain complex. -/

/- The coaugmentation `Γ(C_total, I^•) ⟶` the zeroth column of the Čech bicomplex. -/

/- The coaugmentation is killed by the first Čech differential. -/

/- Degree-`n` functor sending an abelian sheaf on `C_total` to `Γ(C_n, G_n)`. -/

/- Stagewise global sections are additive. -/

/- The Čech differential as a natural transformation of stagewise global sections. -/

variable [(fiberSectionsTotalFunctor F J).Additive]
variable [(fiberSectionsTotalFunctor F J).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}))]

/- Nonnegative first-page target: `H^q` of the derived functor of `Γ(C_n, (-)_n)`. -/

/- The Čech differential on nonnegative first-page functors. -/

/- Successor of a nonnegative integer remains nonnegative. -/
theorem fiber_nonneg_succ {n : ℤ} (hn : 0 ≤ n) : 0 ≤ n + 1 := by
  omega

/- `toNat` converts a successor of a nonnegative integer into a successor of naturals. -/
theorem fiber_toNat_succ_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    (n + 1).toNat = n.toNat + 1 := by
  omega

/- First-page target `K ↦ H^q(C_p, K_p)`, vanishing for `p < 0`. -/

/- Nonnegative bidegrees of `fiberPageOneFunctor` recover `fiberPageOneFunctorNonneg`. -/

/- The first-page differential `d₁^{p,q} : E₁^{p,q} ⟶ E₁^{p+1,q}`. -/

/- First-page groups in negative Čech degree vanish. -/

/- Abutment functor `K ↦ H^n(C_total, K)`. -/
#check (CategoryTheory.Grothendieck.fiberAbutmentFunctor F J :
  ∀ (n : ℤ),
    DerivedCategory.Plus (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      AddCommGrpCat.{max u w})

/- Evaluation of `fiberAbutmentFunctor` is cohomology of `RΓ(C_total, -)`. -/

/- For a bounded-below complex of injectives representing `K`, vertical homology of
`fiberSectionsBicomplex` recovers the first-page target. -/

/- The coaugmentation-to-total comparison is a quasi-isomorphism when every term of `I`
is injective. -/

end CategoryTheory.Grothendieck
