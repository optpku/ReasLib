/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skyscraper module presheaves and stalks

This file constructs the module-presheaf skyscraper at a point.  On an open containing the point,
its value is a stalk module restricted along the germ map; away from the point, its value is the
zero module.  This gives the module-valued refinement of the usual stalk-skyscraper adjunction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite TopCat
  TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Skyscraper

variable {X : TopCat.{u}}

/-- The value on `U` of the skyscraper module presheaf attached to an `Oₓ`-module: restrict
scalars along `O(U) ⟶ Oₓ` when `x ∈ U`, and use the zero module otherwise. -/
@[stacks 007K "module-presheaf skyscraper value"]
noncomputable def obj (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) (U : (Opens X)ᵒᵖ) :
    ModuleCat ((ringPresheafOfComm O).obj U) :=
  @dite (ModuleCat ((ringPresheafOfComm O).obj U))
    (x ∈ U.unop) (Classical.dec _)
    (fun h => (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N)
    (fun _ => ⊤_ ModuleCat.{u} ((ringPresheafOfComm O).obj U))

/-- The restriction map of a skyscraper module presheaf.  On neighborhoods of `x` it is the
canonical comparison between two successive scalar restrictions; otherwise it is zero. -/
noncomputable def map (O : X.Presheaf CommRingCat.{u}) (x : X)
    (N : ModuleCat (O.stalk x)) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    obj O x N U ⟶
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).obj
        (obj O x N V) :=
  @dite (obj O x N U ⟶
      (ModuleCat.restrictScalars ((ringPresheafOfComm O).map f).hom).obj
        (obj O x N V))
    (x ∈ V.unop) (Classical.dec _)
    (fun hV =>
      let hU : x ∈ U.unop := f.unop.le hV
      eqToHom (dite_eq_left hU) ≫
        (ModuleCat.restrictScalarsComp'App
          (O.map f).hom (O.germ V.unop x hV).hom
          (O.germ U.unop x hU).hom
          (congrArg (fun k => k.hom) (O.germ_res' f x hV).symm :
            (O.germ U.unop x hU).hom =
              (O.germ V.unop x hV).hom.comp (O.map f).hom) N).hom ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (eqToHom
            (dite_eq_left hV : obj O x N V =
              (ModuleCat.restrictScalars (O.germ V.unop x hV).hom).obj N).symm))
    (fun _ => 0)

/-- The component on `U` of the skyscraper morphism induced by a map of stalk modules. -/
noncomputable def mapApp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {N N' : ModuleCat (O.stalk x)} (f : N ⟶ N') (U : (Opens X)ᵒᵖ) :
    obj O x N U ⟶ obj O x N' U :=
  @dite (obj O x N U ⟶ obj O x N' U)
    (x ∈ U.unop) (Classical.dec _)
    (fun h =>
      eqToHom (dite_eq_left h) ≫
        (ModuleCat.restrictScalars (O.germ U.unop x h).hom).map f ≫
        eqToHom
          (dite_eq_left h : obj O x N' U =
            (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N').symm)
    (fun _ => 0)

namespace RestrictScalars

end RestrictScalars

/-- The component of the adjunction map from a module presheaf to a skyscraper.  On a
neighborhood it is the germ map followed by the given map of stalk modules, and away from the
point it is zero. -/
noncomputable def toApp (O : X.Presheaf CommRingCat.{u}) (x : X)
    {F : PresheafOfModules (ringPresheafOfComm O)} {N : ModuleCat (O.stalk x)}
    (f : PresheafOfModules.stalkModuleCatOfCommRing F x ⟶ N)
    (U : (Opens X)ᵒᵖ) : F.obj U ⟶ obj O x N U :=
  @dite (F.obj U ⟶ obj O x N U) (x ∈ U.unop) (Classical.dec _)
    (fun h =>
      PresheafOfModules.germToStalk F x U.unop h ≫
        (ModuleCat.restrictScalars (O.germ U.unop x h).hom).map f ≫
        eqToHom
          (dite_eq_left h : obj O x N U =
            (ModuleCat.restrictScalars (O.germ U.unop x h).hom).obj N).symm)
    (fun _ => 0)

end PresheafOfModules.Skyscraper
