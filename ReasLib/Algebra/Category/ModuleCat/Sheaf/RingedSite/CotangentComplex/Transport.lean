/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Functoriality
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction

/-!
# Transport of cotangent complexes along isomorphisms

An isomorphic commuting diagram of base and algebra sheaves identifies their
standard cotangent complexes, after restriction to the target coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HomologicalComplex ComplexShape
open scoped Simplicial

set_option backward.privateInPublic true

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex.Transport

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable {A A' B B' : Sheaf J CommRingCat.{u}}
variable (eA : A ≅ A') (eB : B ≅ B') (φ : A ⟶ B) (φ' : A' ⟶ B')

private theorem inverseSquare (h : eA.hom ≫ φ' = φ ≫ eB.hom) :
    eA.inv ≫ φ = φ' ≫ eB.inv := by
  apply (cancel_mono eB.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, ← Category.assoc, eA.inv_hom_id, Category.id_comp]

end SheafOfModules.RingedSite.CotangentComplex.Transport
