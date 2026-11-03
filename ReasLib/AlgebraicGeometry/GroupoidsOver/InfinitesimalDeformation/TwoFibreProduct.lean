/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StrongRimSchlessinger.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation.Morphism

/-!
# Six-term Inf/T sequence of a 2-fibre product

The five A-linear maps of the exact sequence
`0 → Inf_w(M) → Inf_x(M) × Inf_z(M) → Inf_y(M) → T_w(M) → T_x(M) × T_z(M) → T_y(M)`
at a fibre object of `X ×_Y Z`, including the connecting map that inserts an
infinitesimal automorphism of `y` into the 2-fibre-product comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open CategoryTheory.BasedCategory
open FiberedCategoryOver.Groupoids (  toBasedFunctor)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}
variable {A : CommRingCat.{u}} {σA : Spec A ⟶ S}

section FibreProduct

variable {X Y Z : GroupoidsOver S}
variable (p : X ⟶ Y) (q : Z ⟶ Y)

end FibreProduct

end AlgebraicGeometry.GroupoidsOver
