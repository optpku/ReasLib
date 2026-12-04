/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import Mathlib.CategoryTheory.Action.Continuous
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Pullback
public import ReasLib.CategoryTheory.Sites.Pullback.SliceComparison
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Pullback of constant sheaves on the small étale site

For a morphism of schemes `f : Y ⟶ X`, `constantSheafBaseChangeIso`
identifies the inverse image of the constant sheaf with value `A` on
`X` with the constant sheaf with value `A` on `Y`. Under the sheafification
and left Kan extension assumptions, the isomorphism follows from the
constant-sheaf and global-sections adjunctions and preservation of the
terminal étale object by base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty CategoryTheory.Action.ModuleCat
open AlgebraicGeometry
universe u v w
namespace AlgebraicGeometry.Scheme
variable {Y X : Scheme.{u}} (f : Y ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
/-- Constant sheaves pull back through the actual constant/global-section adjunctions. -/
noncomputable def constantSheafBaseChangeIso
    (D : Type v) [Category.{w} D]
    [HasWeakSheafify Y.smallEtaleTopology D]
    [HasWeakSheafify X.smallEtaleTopology D]
    [∀ P : X.Etaleᵒᵖ ⥤ D, (smallEtalePullback f).op.HasLeftKanExtension P]
    (A : D) :
    ((smallEtalePullback f).sheafPullback D X.smallEtaleTopology Y.smallEtaleTopology).obj
      ((constantSheaf X.smallEtaleTopology D).obj A) ≅
        (constantSheaf Y.smallEtaleTopology D).obj A := by
  let t : X.Etale := terminal X.Etale
  let ht : IsTerminal t := terminalIsTerminal
  letI : PreservesFiniteLimits (smallEtalePullback f) := by
    change PreservesFiniteLimits
      (MorphismProperty.Over.pullback (T := Scheme.{u}) @AlgebraicGeometry.Etale.{u} ⊤ f)
    infer_instance
  let ht' : IsTerminal ((smallEtalePullback f).obj t) :=
    ht.isTerminalObj (smallEtalePullback f) t
  exact (((constantSheafAdj X.smallEtaleTopology D ht).comp
      (smallEtalePullback_sheafAdjunction f D)).leftAdjointUniq
        (constantSheafAdj Y.smallEtaleTopology D ht')).app A

variable (Λ : Type (u + 1)) [Ring Λ]

end AlgebraicGeometry.Scheme
