/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.Bicomplex

/-!
# Čech–injective double complex on a morphism diagram of sites

In Situation 85.3.3 case A, a cochain complex `I` of abelian sheaves on `C_total`
determines the double complex `A^{p,q} = Γ(C_p, I^q_p)` whose horizontal
differentials are those of `globalSectionsComplex` and whose vertical
differentials come from `I`. The associated first-page and abutment functors on
`DerivedCategory.Plus` recover `H^q(C_p, K_p)` and `H^n(C_total, K)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex ComplexShape DerivedCategory ZeroObject
open scoped HomologicalComplex₂

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget AddCommGrpCat.{w})]

/- The Čech cochain functor on abelian sheaves on `C_total` preserves zero morphisms. -/

/- The Čech cochain functor on abelian sheaves on `C_total` is additive. -/

/- The ℕ-indexed cochain of vertical complexes `p ↦ (q ↦ Γ(C_p, I^q_p))`. -/

/- The Čech–injective double complex functor, reindexed from nonnegative Čech degree. -/

/- The double complex `A^{p,q} = Γ(C_p, I^q_p)` of a cochain complex of abelian sheaves. -/

/- Nonnegative columns of `sectionsBicomplex` recover stagewise global sections of `I`. -/

/- Negative Čech columns of `sectionsBicomplex` vanish. -/

/- The functor `F ↦ Hom(ℤ, F)`, equivalently `Γ(C_total, F)` after Yoneda. -/

/- `globalSectionsTotalFunctor` recovers `globalSectionsTotal`. -/

/- Global sections of the total site, as a Hom functor, preserve zero morphisms. -/

/- The coaugmentation source `Γ(C_total, I^•)` as a cochain complex. -/

/- The coaugmentation `Γ(C_total, I^•) ⟶` the zeroth column of the Čech bicomplex. -/

/- The coaugmentation is killed by the first Čech differential. -/

/- Degree-`n` functor sending an abelian sheaf on `C_total` to `Γ(C_n, F_n)`. -/

/- Stagewise global sections are additive. -/

/- The Čech differential as a natural transformation of stagewise global sections. -/

/- Nonnegative first-page target: `H^q` of the derived functor of `Γ(C_n, (-)_n)`. -/

/- The Čech differential on nonnegative first-page functors. -/

/- Successor of a nonnegative integer remains nonnegative. -/

/- `toNat` converts a successor of a nonnegative integer into a successor of naturals. -/

/- First-page target `K ↦ H^q(C_p, K_p)`, vanishing for `p < 0`. -/

/- Nonnegative bidegrees of `pageOneFunctor` recover `pageOneFunctorNonneg`. -/

/- The first-page differential `d₁^{p,q} : E₁^{p,q} ⟶ E₁^{p+1,q}`. -/

/- First-page groups in negative Čech degree vanish. -/

/- Abutment functor `K ↦ H^n(C_total, K)`. -/

/- Evaluation of `abutmentFunctor` is cohomology of `RΓ(C_total, -)`. -/

/- For a bounded-below complex of injectives representing `K`, vertical homology of
`sectionsBicomplex` recovers the first-page target. -/

/- The coaugmentation-to-total comparison is a quasi-isomorphism when every term of `I`
is injective. -/

end CategoryTheory.SimplicialSites
