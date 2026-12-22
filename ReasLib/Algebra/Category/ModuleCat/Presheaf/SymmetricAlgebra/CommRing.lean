/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Commutative-ring-valued symmetric-algebra presheaves

This file bundles the sectionwise symmetric algebra of a module presheaf as a presheaf of
commutative rings, together with its canonical structure map from the base presheaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricAlgebra

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
variable (F : PresheafOfModules.{w} (ringPresheaf 𝒪))

/-- The commutative symmetric algebra of the module of sections over one object. -/
abbrev commRingObj (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (_root_.SymmetricAlgebra (𝒪.obj U) (sectionObj 𝒪 F U))

/-- The restriction morphism on sectionwise commutative symmetric algebras. -/
noncomputable abbrev commRingMap {U V : Cᵒᵖ} (i : U ⟶ V) :
    commRingObj 𝒪 F U ⟶ commRingObj 𝒪 F V :=
  CommRingCat.ofHom (restrictionRingHom 𝒪 F i)

/-- The objectwise algebra map into the sectionwise commutative symmetric algebra. -/
abbrev commRingUnitApp (U : Cᵒᵖ) :
    𝒪.obj U ⟶ commRingObj 𝒪 F U :=
  CommRingCat.ofHom
    (algebraMap (𝒪.obj U) (_root_.SymmetricAlgebra (𝒪.obj U) (sectionObj 𝒪 F U)))

end PresheafOfModules.SymmetricAlgebra
