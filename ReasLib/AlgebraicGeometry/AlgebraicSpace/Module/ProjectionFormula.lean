/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing

/-!
# Ringed-topos morphisms from étale ring maps and the projection-formula mate

A homomorphism `A ⟶ f_small,* B` of étale ring sheaves presents a morphism of small étale
ringed topoi. The associated module adjunction supplies the canonical projection-formula map
`F ⊗ f_* G ⟶ f_*(f^* F ⊗ G)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Sheaf.InternalModule
open RingedSite RingedSite.ToposHom
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace EtaleModules

variable {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable {A : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}
  {B : Sheaf (smallEtaleTopology X) CommRingCat.{u}}

end EtaleModules

end AlgebraicGeometry.AlgebraicSpace
