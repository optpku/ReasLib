/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.Resolution
public import ReasLib.RingTheory.CotangentComplex.Resolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.PolynomialEvaluation
import StacksCheckRecall

/-!
# Polynomial simplicial resolutions of an algebra

Remark 92.5.5 defines polynomial simplicial resolutions, records their equivalent
characterizations and existence, and computes derived lower shriek and cotangent complexes
using any such resolution.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SimplicialObject
open Algebra
open Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial.Site
open SSet.modelCategoryQuillen
open AlgebraicTopology
open HomologicalComplex
open scoped CategoryTheory

universe u q q'

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {P : SimplicialObject (CommAlgCat.{u} A)}
variable (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B))

/- Remark 92.5.5 (Resolutions) (1): a resolution of `B` over `A` is an augmented
simplicial `A`-algebra `ε : P ⟶ B` with each `P.obj n` a polynomial `A`-algebra and
with `ε` a trivial Kan fibration of simplicial sets. -/
@[stacks 08QI]
#check (Algebra.PolynomialSite.IsResolution ε : Prop)

section Characterization

variable (hP : ∀ n, IsPolynomial A (P.obj n))
variable (h_surj : ∀ n, Function.Surjective ((forget (CommAlgCat.{u} A)).map (ε.app n)))

/- Remark 92.5.5 (Resolutions) (2): if each `P.obj n` is a polynomial `A`-algebra
surjecting onto `B`, then being a resolution, a quasi-isomorphism on associated complexes,
and a homotopy equivalence of simplicial sets are equivalent. -/

end Characterization

section Evaluation

variable (hP : ∀ n, IsPolynomial A (P.obj n))
variable (hε : I.rlp (underlyingSSetMap ε))

section AbelianGroups

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})]

/- Remark 92.5.5 (Resolutions) (3): a resolution gives a cosimplicial polynomial-site
object, and derived lower shriek is computed functorially by evaluation on it. -/

end AbelianGroups

section Modules

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

end Modules

end Evaluation

/- Remark 92.5.5 (Resolutions) (4): resolutions exist for every ring map `A → B`.
The formal construction does not require the simplicial computations for the standard
resolution. -/

/- Remark 92.5.5 (Resolutions) (5): the standard resolution of `B` over `A` is a
resolution, so the terminology agrees with that construction. -/

section CotangentComplex

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

variable [IsResolution ε]

/- Remark 92.5.5 (Resolutions) (6): any resolution computes the cotangent complex in
`D(B)` by evaluation of the presheaf of scalar-extended differentials. -/

end CotangentComplex
