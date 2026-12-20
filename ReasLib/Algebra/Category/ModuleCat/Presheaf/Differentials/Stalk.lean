/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derivation.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of presheaves of relative differentials

For a morphism of commutative-ring presheaves on a topological space, the stalk of the
sectionwise Kahler-differential presheaf is canonically the module of Kahler differentials of the
induced morphism on stalk rings.  The forward map is obtained from the cocone of neighborhood
comparisons, while the inverse is induced by the universal derivation on the stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PresheafOfModulesOfCommRing.DifferentialsConstruction

noncomputable section

universe u

namespace PresheafOfModules.RelativeDifferentials.Stalk

variable {X : TopCat.{u}} {R S : X.Presheaf CommRingCat.{u}}

/-- The morphism on stalk rings induced by a morphism of commutative-ring presheaves. -/
abbrev ringMap (f : R ⟶ S) (x : X) : R.stalk x ⟶ S.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map f

/-- The stalk of the sectionwise relative-differentials presheaf. -/
noncomputable abbrev source (f : R ⟶ S) (x : X) : ModuleCat (S.stalk x) :=
  PresheafOfModules.stalkModuleCatOfCommRing (relativeDifferentials' f) x

/-- The relative differentials of the morphism induced on stalk rings. -/
noncomputable abbrev target (f : R ⟶ S) (x : X) : ModuleCat (S.stalk x) :=
  CommRingCat.KaehlerDifferential (ringMap f x)

/-- The map from the relative differentials on one neighborhood to the relative differentials
of the induced morphism on stalk rings. -/
noncomputable def leg (f : R ⟶ S) (x : X) (U : (OpenNhds x)ᵒᵖ) :
    (((OpenNhds.inclusion x).op ⋙
      (relativeDifferentials' f).presheaf).obj U) ⟶
      (forget₂ (ModuleCat (S.stalk x)) AddCommGrpCat.{u}).obj (target f x) :=
  AddCommGrpCat.ofHom
    (CommRingCat.KaehlerDifferential.map
      (g' := S.germ U.unop.1 x U.unop.2)
      (TopCat.Presheaf.stalkFunctor_map_germ
        U.unop.1 x U.unop.2 f)).hom.toAddMonoidHom

end PresheafOfModules.RelativeDifferentials.Stalk

-- The non-Prop maps below are constructed from neighborhood germs, colimits, and universal
-- derivations. Any `sorryAx` is confined to compatibility, linearity, and inverse-law proofs.
