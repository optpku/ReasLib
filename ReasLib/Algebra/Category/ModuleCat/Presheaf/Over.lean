/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of module presheaves to slice categories

This leaf owns the object- and morphism-level restriction of a module presheaf to a slice category.
It is independent of compatible-section constructions.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace PresheafOfModules

variable {D : Type u} [Category.{v} D] {R : Dᵒᵖ ⥤ RingCat.{w}}

variable (R) in
/-- The restriction functor from module presheaves on `D` to module presheaves on `D / U`. -/
noncomputable def overFunctor (U : D) :
    PresheafOfModules.{z} R ⥤ PresheafOfModules.{z} ((Over.forget U).op ⋙ R) :=
  pushforward (𝟙 _)

/-- The restriction of a module presheaf to the slice category `D / U`. -/
noncomputable abbrev over (M : PresheafOfModules.{z} R) (U : D) :
    PresheafOfModules.{z} ((Over.forget U).op ⋙ R) :=
  (overFunctor R U).obj M

/-- The restriction of a module-presheaf morphism to the slice category `D / U`. -/
noncomputable abbrev Hom.over {M N : PresheafOfModules.{z} R} (ψ : M ⟶ N) (U : D) :
    M.over U ⟶ N.over U :=
  (overFunctor R U).map ψ

namespace Restriction

variable (R : Dᵒᵖ ⥤ RingCat.{w}) (U : D)

/-- The objectwise comparison from slice restriction to plain precomposition. -/
noncomputable def overAppIso (M : PresheafOfModules.{z} R) (X : (Over U)ᵒᵖ) :
    (M.over U).obj X ≅ M.obj ((Over.forget U).op.obj X) :=
  (idComponentApp' (𝟙 ((Over.forget U).op ⋙ R)) rfl
    ((PresheafOfModules.pushforward₀ (Over.forget U) R).obj M) X).symm

end Restriction

end PresheafOfModules
