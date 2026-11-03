/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.OverAbelian

/-!
# Structure sheaf and modules on the small étale site of an algebraic space

The structure sheaf assigns to an étale chart its ring of global sections. Module sheaves
are sheaves of modules over this ring sheaf on the small étale topology.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The ring presheaf on the small étale site of `X` with value `Γ(U, 𝒪_U)`. -/
abbrev structurePresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (smallEtaleSite X)ᵒᵖ ⥤ RingCat.{u} :=
  (smallEtaleToScheme X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

end AlgebraicGeometry.AlgebraicSpace
