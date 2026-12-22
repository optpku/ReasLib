/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.DeRham
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison
public import ReasLib.AlgebraicGeometry.Crystalline.Module
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.RingTheory.DividedPowers.FirstOrder
public import ReasLib.RingTheory.DividedPowers.BilinearExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials

/-!
# The connection of a crystal of modules

The crystal transition on the split divided-power first-order thickening induces
a connection valued in the sheaf tensor with divided-power relative differentials.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation TensorProduct

noncomputable section

universe u

namespace CrystallineModuleSheaf.CrisModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

-- Visibility justification: these coordinate models are private implementations of
-- the geometric pullback, rather than additional public module-sheaf constructions.

set_option backward.privateInPublic true in
private def pullbackSection {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules)
    (U : Opens Z) (m : M.val.obj (op U)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) m

set_option backward.privateInPublic true in
private def transitionPullback {Y Z W : Scheme.{u}} (q : Y ⟶ Z) (a b : Z ⟶ W)
    (a' b' : Y ⟶ W) (ha : q ≫ a = a') (hb : q ≫ b = b')
    (M : W.Modules) (c : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback b).obj M) :
    (Scheme.Modules.pullback a').obj M ⟶ (Scheme.Modules.pullback b').obj M :=
  (Scheme.Modules.pullbackCongr ha).inv.app M ≫
    (Scheme.Modules.pullbackComp q a).inv.app M ≫
    (Scheme.Modules.pullback q).map c ≫
    (Scheme.Modules.pullbackComp q b).hom.app M ≫
    (Scheme.Modules.pullbackCongr hb).hom.app M

end CrystallineModuleSheaf.CrisModuleSheaf

