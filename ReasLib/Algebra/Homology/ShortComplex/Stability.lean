/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stable Biproducts of Short Complexes

This leaf packages the biproduct morphism associated to a homotopy equivalence
of short complexes. The chain-complex realization through a selected pair of
degrees belongs in a separate bridge layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.ShortComplex.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {S T : ShortComplex C}

/-- Stacks 00S3: the stable biproduct morphism associated to a homotopy equivalence of
short complexes. -/
@[stacks 00S3 "stable biproduct morphism"]
noncomputable def stableBiprodHom (e : S.HomotopyEquiv T) :
    S.X₁ ⊞ T.X₂ ⟶ T.X₁ ⊞ S.X₂ :=
  biprod.lift
    (biprod.desc e.hom.τ₁ e.homotopyInvHomId.h₁)
    (biprod.desc S.f e.inv.τ₂)

/-- The canonical inverse candidate for `stableBiprodHom`. -/
noncomputable def stableBiprodInv (e : S.HomotopyEquiv T) :
    T.X₁ ⊞ S.X₂ ⟶ S.X₁ ⊞ T.X₂ :=
  biprod.lift
    (biprod.desc e.inv.τ₁ (-e.homotopyHomInvId.h₁))
    (biprod.desc (-T.f) e.hom.τ₂)

/-- The explicitly corrected inverse candidate for `stableBiprodHom`.  The
lower-unipotent factor corrects the defect of the raw block inverse. -/
noncomputable def stableBiprodCorrectedInv (e : S.HomotopyEquiv T) :
    T.X₁ ⊞ S.X₂ ⟶ S.X₁ ⊞ T.X₂ :=
  stableBiprodInv e ≫
    (Biprod.unipotentLower
      (e.homotopyInvHomId.h₁ ≫ e.inv.τ₁ - e.inv.τ₂ ≫ e.homotopyHomInvId.h₁)).inv

end CategoryTheory.ShortComplex.HomotopyEquiv
