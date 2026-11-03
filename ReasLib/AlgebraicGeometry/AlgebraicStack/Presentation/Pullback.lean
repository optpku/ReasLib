/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallFunctoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallKernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SelfFibreProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Composition
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Lift

/-!
# Pullback of a presentation along a morphism representable by algebraic spaces

If `g : X' ⟶ X` is representable by algebraic spaces and `P` is a presentation of `X`, the
2-fibre product `U' = U ×_X X'` is an algebraic space, the kernel-pair groupoid of
`U' ⟶ X'` presents `X'`, and the projections `U' ⟶ U` and `R' ⟶ R` induce a morphism of
groupoids whose small quotient-stack map 2-commutes with `g`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids Functor Opposite Bicategory BasedNatIso
open scoped Bicategory CategoryTheory.TwoFibreProduct Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Presentation

variable {S : Scheme.{u}} {X X' : GroupoidsOver S} 

end Presentation

end AlgebraicGeometry.AlgebraicStack
