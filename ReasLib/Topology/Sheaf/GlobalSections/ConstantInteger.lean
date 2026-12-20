/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.Topology.Opens.Instances
public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-!
# The constant integer sheaf and global sections

On the opens site of a topological space, the whole space is the terminal open.
When weak sheafification is available, `constantIntegerSheaf` is the constant
abelian sheaf associated to the integers. The equivalence
`constantIntegerHomEquivTopSection` identifies morphisms from this sheaf to an
abelian sheaf with sections of that sheaf over the whole space. The correspondence
takes a morphism to the image of the global section determined by `1 : ℤ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf

variable (Y : TopCat.{u})
variable [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]

/-- The top open of a topological space is terminal in its opens category. -/
def topOpenIsTerminal : IsTerminal (⊤ : Opens Y) :=
  CategoryTheory.Limits.isTerminalTop

/-- The constant sheaf of integers on a topological space. -/
abbrev constantIntegerSheaf : Y.Sheaf AddCommGrpCat.{u} :=
  CategoryTheory.constantIntegerSheaf (Opens.grothendieckTopology Y)

/-- Morphisms from the constant integer sheaf are equivalent to sections on the top open. -/
noncomputable def constantIntegerHomEquivTopSection
    (G : Y.Sheaf AddCommGrpCat.{u}) :
    (constantIntegerSheaf Y ⟶ G) ≃ G.obj.obj (Opposite.op (⊤ : Opens Y)) :=
  (CategoryTheory.Sheaf.globalSectionsEquivConstantIntegerSheafHomOnSite
      (Opens.grothendieckTopology Y) G).symm.trans
    (CategoryTheory.Iso.addCommGroupIsoToAddEquiv
      ((CategoryTheory.Sheaf.ΓNatIsoSheafSections
        (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
        (topOpenIsTerminal Y)).app G)).toEquiv

end TopCat.Sheaf
