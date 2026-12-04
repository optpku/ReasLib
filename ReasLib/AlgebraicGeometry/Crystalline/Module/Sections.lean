/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.ULift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.AlgebraicGeometry.Crystalline.Module

/-!
# Abelian global sections of crystalline modules

`abelianGlobalSections` evaluates the underlying abelian presheaf of a module
sheaf on the whole thickening. A comparison morphism from a pulled-back module
induces a map on global sections by pulling back sections along the thickening
morphism and then applying the comparison.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf

@[expose] public section

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Crystalline

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (S : Scheme.{u}) (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

/-- Global sections of a module sheaf, viewed as an abelian group. -/
def abelianGlobalSections {Y : Scheme.{u}} (M : Y.Modules) : AddCommGrpCat.{u} :=
  (Scheme.Modules.presheaf M).obj (op ⊤)

/-- Unfolding of abelian global sections as top-open values of the underlying presheaf. -/
theorem abelianGlobalSections_eq {Y : Scheme.{u}} (M : Y.Modules) :
    abelianGlobalSections M = (Scheme.Modules.presheaf M).obj (op ⊤) :=
  rfl

/-- Global sections along a thickening morphism, after applying a module comparison. -/
def abelianGlobalSections_map {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {MY : Y.Modules} {MZ : Z.Modules}
    (φ : (Scheme.Modules.pullback f).obj MZ ⟶ MY) :
    abelianGlobalSections MZ ⟶ abelianGlobalSections MY :=
  Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app MZ) ⊤ ≫
    eqToHom
      (by
        have hU : f ⁻¹ᵁ (⊤ : Z.Opens) = ⊤ := rfl
        change
          (Scheme.Modules.presheaf
              ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj MZ))).obj
            (op ⊤) =
          (Scheme.Modules.presheaf ((Scheme.Modules.pullback f).obj MZ)).obj (op ⊤)
        simp [Scheme.Modules.pushforward_obj_obj, hU]) ≫
    Modules.Hom.app φ ⊤

end AlgebraicGeometry.Scheme.Crystalline

namespace CrystallineModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

end CrystallineModuleSheaf

namespace AlgebraicGeometry.Scheme.Crystalline

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (S : Scheme.{u}) (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

end AlgebraicGeometry.Scheme.Crystalline
