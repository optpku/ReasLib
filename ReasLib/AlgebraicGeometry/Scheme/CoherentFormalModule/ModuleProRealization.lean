/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtension
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Ambient-module pro-realizations of coherent formal modules

Coherent formal modules are realized in the pro-category of all module sheaves. Unlike
the quasicoherent realization, this construction does not require the ambient scheme to be
Noetherian.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/-- The pro-object of ambient module sheaves represented by the stages of a coherent formal
module. -/
noncomputable def moduleProFunctor {X : Scheme.{u}} (I : X.IdealSheafData) :
    CoherentFormalModules X I ⥤ Pro X.Modules :=
  (IsCoherentFormalModuleSystem I).ι ⋙
    (Functor.whiskeringRight ℕᵒᵖ
      (RingedSpace.Coh X.toRingedSpace) X.Modules).obj
        (SheafOfModules.isCoherent X.ringCatSheaf).ι ⋙
    Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ

/-- The ambient-module pro-object on `Spec A` represented by the sheaves associated to
`H⁰(U, Fₙ)`. -/
noncomputable def sectionsModuleProObject {A : Type u} [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) {J : U.toScheme.IdealSheafData}
    (F : CoherentFormalModules U.toScheme J) :
    Pro (Spec (CommRingCat.of A)).Modules :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj
    (F.obj ⋙ (SheafOfModules.isCoherent U.toScheme.ringCatSheaf).ι ⋙
      Scheme.Hom.globalSectionsFunctor U.ι ⋙
      (@AlgebraicGeometry.tildeEquiv (CommRingCat.of A)).functor ⋙
      Scheme.QCoh.inclusion (Spec (CommRingCat.of A)))

/-- An ambient-module pro-object canonically extends along `I` when it lies in the essential
image of `moduleProFunctor I`. -/
def CanonicallyExtendsTo {X : Scheme.{u}} (I : X.IdealSheafData)
    (P : Pro X.Modules) : Prop :=
  (moduleProFunctor I).essImage P

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The ambient-module pro-object obtained by pushing forward the stages of a formal module. -/
noncomputable def pushforwardProObject {X : Scheme.{u}} (U : X.Opens)
    {J : U.toScheme.IdealSheafData} (F : CoherentFormalModules U.toScheme J) :
    Pro X.Modules :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj
    (F.obj ⋙ (SheafOfModules.isCoherent U.toScheme.ringCatSheaf).ι ⋙
      Scheme.Modules.pushforward U.ι)

end AlgebraicGeometry.Scheme.CoherentFormalModules
