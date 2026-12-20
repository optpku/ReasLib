/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Algebraic spaces from open covers

An fppf sheaf covered by algebraic open subspaces is an algebraic space when the
coproduct of the covering subspaces in fppf sheaves is algebraic.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {I : Type v} {F : (Over S)ᵒᵖ ⥤ Type u}
variable (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
variable {X : I → AlgebraicSpace S} (ι : ∀ i, (X i).functorOfPoints ⟶ F)
variable (h_open : ∀ i, (over (@IsOpenImmersion)).presheaf (ι i))
variable (c : Cofan (fun i ↦
    (⟨(X i).functorOfPoints, (X i).isSheaf⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))))
variable (hc : IsColimit c)
variable (h_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
    (Cofan.IsColimit.desc hc (fun i ↦
      (⟨ι i⟩ : (⟨(X i).functorOfPoints, (X i).isSheaf⟩ :
        Sheaf (Scheme.fppfTopology.over S) (Type u)) ⟶
          (⟨F, hF⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))))).hom)

include hF ι h_open c hc h_surj

variable (h_coprod : IsAlgebraicSpace c.pt.obj)

/-- The atlas of the sheaf coproduct followed by the canonical map to the
covered sheaf. -/
def ofOpenCover_atlasMap : yoneda.obj h_coprod.atlas.choose ⟶ F :=
  h_coprod.atlas.choose_spec.choose ≫
    (Cofan.IsColimit.desc hc (fun i ↦
      (⟨ι i⟩ : (⟨(X i).functorOfPoints, (X i).isSheaf⟩ :
        Sheaf (Scheme.fppfTopology.over S) (Type u)) ⟶
          (⟨F, hF⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))))).hom

include h_coprod

end AlgebraicGeometry.AlgebraicSpace
