/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.Functoriality

open CategoryTheory TopologicalSpace TopCat
universe u
namespace CategoryTheory.SimplicialObject
variable {X Y : SimplicialObject TopCat.{u}} (f : Y ⟶ X) (n : SimplexCategoryᵒᵖ)

/- Lemma 85.2.4: the degreewise square for inverse image of opens. -/

variable [HasWeakSheafify (zariskiTopology Y) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology (Y.obj n)) (Type u)]

variable [∀ P : (Opens (X.obj n))ᵒᵖ ⥤ Type u, (Opens.map (f.app n)).op.HasLeftKanExtension P]

/- Lemma 85.2.4: the natural componentwise inverse-image comparison. -/

end CategoryTheory.SimplicialObject
