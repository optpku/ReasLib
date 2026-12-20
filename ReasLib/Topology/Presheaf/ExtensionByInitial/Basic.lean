/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import ReasLib.Topology.Opens.Subspace

/-!
# Extension by initial object: presheaf-level construction

Given an open subset `U` of a topological space `X` and a presheaf `ℱ` on `U`, the
extension-by-initial-object `jₚ!(ℱ)` is the presheaf on `X` defined by:
- On `V ⊆ U`: the original sections `ℱ(V ∩ U)` (which is just `ℱ(V)` via the subspace topology)
- On `V ⊄ U`: the initial object `⊥`

This module constructs the presheaf and its functoriality. The sheaf-level construction
(sheafification of `jₚ!`) is in `Topology.Sheaf.ExtensionByInitial`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace TopologicalSpace.Opens
open CategoryTheory.Limits TopCat.Opens.Subspace
open scoped ZeroObject

noncomputable section

universe w v u

namespace TopCat.Presheaf.ExtensionByInitial

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [HasInitial C]

open Classical in
/-- The value of extension-by-initial on an ambient open `V`:
sections of `ℱ` on the preimage if `V ≤ U`, otherwise the initial object. -/
public abbrev value (U : Opens X) (ℱ : (space U).Presheaf C) (V : (Opens X)ᵒᵖ) : C :=
  if unop V ≤ U then
    ℱ.obj (op (preimageOpen U (unop V)))
  else
    ⊥_ C

/-- On an ambient open contained in `U`, the value is the original section object. -/
public theorem value_eq_of_le (U : Opens X) (ℱ : (space U).Presheaf C)
    {V : (Opens X)ᵒᵖ} (hV : unop V ≤ U) :
    value U ℱ V = ℱ.obj (op (preimageOpen U (unop V))) :=
  ite_eq_left hV

/-- On an ambient open not contained in `U`, the value is the initial object. -/
public theorem value_eq_of_not_le (U : Opens X) (ℱ : (space U).Presheaf C)
    {V : (Opens X)ᵒᵖ} (hV : ¬ unop V ≤ U) :
    value U ℱ V = ⊥_ C :=
  ite_eq_right hV

open Classical in
/-- The restriction map in extension-by-initial. -/
public noncomputable def map (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    value U ℱ V ⟶ value U ℱ W :=
  if hV : unop V ≤ U then
    let hW : unop W ≤ U := le_trans i.unop.le hV
    eqToHom (value_eq_of_le U ℱ hV) ≫
      ℱ.map ((Opens.map (inclusion U)).map i.unop).op ≫
        eqToHom (value_eq_of_le U ℱ hW).symm
  else
    eqToHom (value_eq_of_not_le U ℱ hV) ≫ initial.to (value U ℱ W)

end TopCat.Presheaf.ExtensionByInitial

end

end
