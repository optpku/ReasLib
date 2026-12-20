/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp
public import ReasLib.CategoryTheory.Sites.Cohomology.Map

/-!
# Cohomology maps for étale Mayer–Vietoris squares

The inclusions of two opens of a scheme give arrows to the terminal object
of its small étale site. A morphism of coefficient sheaves induces a map on
cohomology at any object of the site. The module also packages the two maps
at the middle objects of a Mayer–Vietoris square as a biproduct map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace EtaleMayerVietoris

/-- The morphism from the first open to `X` in the small etale site. -/
abbrev leftToSpace (X : Scheme.{u}) (U : X.Opens) :
    Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk U.ι

/-- The morphism from the second open to `X` in the small etale site. -/
abbrev rightToSpace (X : Scheme.{u}) (V : X.Opens) :
    Scheme.Etale.mk V.ι ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk V.ι

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

/-- The cohomology map at a small-etale object induced by a coefficient-sheaf morphism. -/
noncomputable abbrev mapAt {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) (W : X.Etale) : F.H' n W ⟶ G.H' n W :=
  Sheaf.cohomologyMap φ n W

/-- The biproduct of the cohomology maps at the two middle objects of a square. -/
noncomputable abbrev mapBiprod
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) :
    F.H' n S.X₂ ⊞ F.H' n S.X₃ ⟶ G.H' n S.X₂ ⊞ G.H' n S.X₃ :=
  biprod.map (mapAt φ n S.X₂) (mapAt φ n S.X₃)

end EtaleMayerVietoris
