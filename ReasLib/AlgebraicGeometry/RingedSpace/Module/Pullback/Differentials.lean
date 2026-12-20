/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison for relative differentials on ringed spaces

A commutative square of ringed spaces makes the pulled universal differential on the upper-left
structure sheaf into a relative derivation.  Its universal pullback descent is the comparison
morphism on relative differentials.  This specialization keeps the ringed-space notation visible
while reusing the site-generic derivation and adjunction infrastructure.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.Differentials

variable {X X' S S' : RingedSpace.{u}}
variable {f : X' ⟶ X} {g : S' ⟶ S} {h : X ⟶ S} {h' : X' ⟶ S'}

/-- The section map obtained by applying the upper structure-sheaf map and then the universal
differential at the upper-left corner. -/
@[stacks 08RU "section formula"]
noncomputable def comparisonSection
    (f : X' ⟶ X) (h' : X' ⟶ S') {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    ((RingedSpace.Hom.pushforward f).obj Ω[h']).val.obj U :=
  (d[h']).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U t)

/-- A morphism is the differential comparison when its adjoint carries every universal
differential to the differential of the corresponding pulled section. -/
def IsComparison
    (tau : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h']) : Prop :=
  ∀ {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U),
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _ tau).val.app U
        ((d[h]).d t) =
      comparisonSection f h' t

end AlgebraicGeometry.RingedSpace.Hom.Differentials
