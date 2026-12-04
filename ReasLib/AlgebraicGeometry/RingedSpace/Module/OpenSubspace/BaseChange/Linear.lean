/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Sections


/-!
# Inverse section maps for open-subspace base change

For a morphism of ringed spaces and an open subspace of its target, pushing a
module forward and then restricting it gives a section module on each open of
the subspace. The other construction restricts the module to the inverse image
of the subspace and then pushes it forward along the restricted morphism.
The additive section maps transport along the equality of the two opens of the
source used to compute these sections. This file proves that the maps are
mutually inverse on every section.
-/

@[expose] public section
open CategoryTheory TopologicalSpace Topology Opposite
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)

/-- The two explicitly defined additive section maps are inverse. -/
theorem sectionInv_hom (M : X.Modules) (W : Opens (Y.restrict V.isOpenEmbedding).carrier)
    (m : ((literalSource f V).obj M).val.obj (op W)) :
    sectionInv f V M W (sectionHom f V M W m) = m := by
  change (M.val.presheaf.map (eqToHom (sectionOpen_eq f V W).symm).op ≫
    M.val.presheaf.map (eqToHom (sectionOpen_eq f V W)).op) m = m
  rw [← Functor.map_comp]
  have h : (eqToHom (sectionOpen_eq f V W).symm).op ≫
      (eqToHom (sectionOpen_eq f V W)).op = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) m

/-- The reverse composite is also the identity on actual sections. -/
theorem sectionHom_inv (M : X.Modules) (W : Opens (Y.restrict V.isOpenEmbedding).carrier)
    (m : ((literalTarget f V).obj M).val.obj (op W)) :
    sectionHom f V M W (sectionInv f V M W m) = m := by
  change (M.val.presheaf.map (eqToHom (sectionOpen_eq f V W)).op ≫
    M.val.presheaf.map (eqToHom (sectionOpen_eq f V W).symm).op) m = m
  rw [← Functor.map_comp]
  have h : (eqToHom (sectionOpen_eq f V W)).op ≫
      (eqToHom (sectionOpen_eq f V W).symm).op = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) m

end AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange
