/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Augment
public import ReasLib.Algebra.Module.LocalizedModule.Away.Map
public import ReasLib.AlgebraicTopology.Cech.OrderedIndex

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace LocalizedModule.Away.Cech.Ordered

variable {R : Type u} [CommRing R]
variable {r : ℕ}

section

variable (f : Fin r → R)

/-- The denominator obtained by multiplying the entries of an increasing Čech tuple. -/
def denominator {p : ℕ} (σ : OrderedCechIndex (Fin r) p) : R :=
  ∏ j, f (σ j)

/-- The degree-`p` ordered Čech term with coefficients in `M`. -/
def term (M : Type (max u v)) [AddCommGroup M] [Module R M] (p : ℕ) :
    ModuleCat.{max u v} R :=
  ModuleCat.of R (∀ σ : OrderedCechIndex (Fin r) p, LocalizedModule.Away (denominator f σ) M)

/-- The degree-zero augmentation into the product of localizations at the generators. -/
noncomputable def augmentationMap (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    ModuleCat.of R M ⟶ term f M 0 :=
  ModuleCat.ofHom (LinearMap.pi fun σ ↦
    LocalizedModule.mkLinearMap (Submonoid.powers (denominator f σ)) M)

end

end LocalizedModule.Away.Cech.Ordered
