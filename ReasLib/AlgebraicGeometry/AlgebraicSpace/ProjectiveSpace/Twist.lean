/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace

/-!
# The twisting sheaf `𝒪(1)` on projective space over an algebraic space

The sheaf `𝒪_{P^n_Y}(1)` is the pullback of the étale transfer of the scheme-level
`𝒪_{P^n_S}(1)`, itself the pullback of the standard twisting sheaf on `P^n_ℤ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The structure morphism of an étale object over `ofScheme n S` as a morphism of schemes
into `P^n_S`. -/
def twistingSheafSchemeHom (n : ℕ) (S : Scheme.{u})
    (U : smallEtaleSite (ofScheme n S)) :
    U.left.left ⟶ AlgebraicGeometry.ProjectiveSpace n S :=
  (Yoneda.fullyFaithful.preimage
    (U.hom : yoneda.obj U.left ⟶
      yoneda.obj (Over.mk (AlgebraicGeometry.ProjectiveSpace.toBase n S)))).left

namespace ProjectiveSpace

end ProjectiveSpace

end AlgebraicGeometry.AlgebraicSpace
