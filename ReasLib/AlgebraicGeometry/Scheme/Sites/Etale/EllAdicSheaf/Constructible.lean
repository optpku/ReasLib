/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf

/-!
# Constructibility of integral ℓ-adic sheaves

On a Noetherian scheme, `ZEllSheaf.IsConstructible` requires each stage of an
integral ℓ-adic sheaf to be constructible on the small étale site. The condition
uses finite locally constant sheaves of abelian groups on the strata.
`ZEllSheaf.constructible` obtains this property from the stagewise
constructibility built into `ZEllSheaf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- An integral ℓ-adic sheaf is constructible when every stage is constructible
on the small étale site. -/
def IsConstructible (F : ZEllSheaf X ℓ) : Prop :=
  ∀ n, IsConstructibleEtale
    (fun {Y : Scheme.{u}} (f : Y ⟶ X) ↦
      ((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology Y.smallEtaleTopology).obj)
    (fun {Y : Scheme.{u}} (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) ↦
      IsFiniteLocallyConstantAddCommGrp G) (F.stage n)

/-- Every integral ℓ-adic sheaf has constructible stages. -/
theorem constructible (F : ZEllSheaf X ℓ) : F.IsConstructible := F.isConstructible

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
