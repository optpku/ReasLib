/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.PPower
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.CategoryTheory.Sites.Derived.Sections.Presheaf
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import Mathlib.CategoryTheory.Functor.OfSequence

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite CrystallineModuleSheaf

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.PPower

noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)] {A : Type u} [CommRing A]
  [Algebra (Int.LocalizationAtPrime p) A]
variable (I : (Spec (.of A)).IdealSheafData)
  (γ : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
  (h_compatible : ∀ (V : (Spec (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
    (γ V).IsDPMorphism (γ ((Spec (.of A)).affineBasicOpen f))
      ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom)
  (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
  (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

end

end AlgebraicGeometry.Scheme.Crystalline.PPower
