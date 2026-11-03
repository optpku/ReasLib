/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Deformation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RimSchlessinger.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.ExactSequence

/-!
# Infinitesimal and tangent maps of a 2-fibre product over `(Sch/S)_fppf`

Unpointed `k`-linear maps on `Inf(ℱ_{-, k, -})` and `Tℱ_{-, k, -}` for
`W = X ×_Y Z`, together with the connecting map obtained from the 2-fibre product
of the associated predeformation categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry ArtinianLocalAlgCat
open FiberedCategoryOver.Groupoids
open scoped Bicategory BasedFunctor

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {X Y Z : GroupoidsOver S}

variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (p : X ⟶ Y) (q : Z ⟶ Y)

end AlgebraicGeometry.GroupoidsOver.Predeformation
