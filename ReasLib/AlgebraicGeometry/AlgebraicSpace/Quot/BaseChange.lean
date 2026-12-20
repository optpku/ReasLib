/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Functor

/-!
# Base change of the functors of quotients

For a morphism `g : B' ⟶ B` of algebraic spaces, the fibre product `X' = X ×_B B'`
and the pullback module `F'` of a quasi-coherent module `F` on `X` yield canonical
identifications of `Q_{F'/X'/B'}` and `Q^{fp}_{F'/X'/B'}` with the original functors
after viewing a test scheme over `B'` as a scheme over `B` via `CostructuredArrow.map g`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B B' : AlgebraicSpace S}

/-- The canonical identification `(X ×_B B') ×_{B'} T ≅ X ×_B T`. -/
def fiberIso (f : X ⟶ B) (g : B' ⟶ B) (σ : SchemeOver B') :
    fiber (pullback.snd f g) σ ≅ fiber f ((CostructuredArrow.map g).obj σ) :=
  pullbackLeftPullbackSndIso f g σ.hom

-- Equal kernels of epimorphisms give factorizations in both directions. Applying
-- any functor and precomposing with a fixed map preserves these factorizations.
private theorem kernelSubobject_map_precomp_eq
    {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [HasZeroMorphisms D] [HasKernels D] (H : C ⥤ D)
    {M Q₁ Q₂ : C} {P : D} (e : P ⟶ H.obj M)
    (p₁ : M ⟶ Q₁) (p₂ : M ⟶ Q₂) [Epi p₁] [Epi p₂]
    (h : kernelSubobject p₁ = kernelSubobject p₂) :
    kernelSubobject (e ≫ H.map p₁) = kernelSubobject (e ≫ H.map p₂) := by
  have factor {Y Z : C} (p : M ⟶ Y) [Epi p] (q : M ⟶ Z)
      (hpq : kernelSubobject p = kernelSubobject q) :
      ∃ a : Y ⟶ Z, p ≫ a = q := by
    have hk : (kernelSubobject p).arrow ≫ q = 0 := by
      rw [hpq]
      exact kernelSubobject_arrow_comp q
    have hk' : kernel.ι p ≫ q = 0 := by
      rw [← kernelSubobject_arrow' p, Category.assoc, hk, comp_zero]
    exact ⟨Abelian.epiDesc p q hk', Abelian.comp_epiDesc p q hk'⟩
  obtain ⟨a, ha⟩ := factor p₁ p₂ h
  obtain ⟨b, hb⟩ := factor p₂ p₁ h.symm
  have ha' : (e ≫ H.map p₁) ≫ H.map a = e ≫ H.map p₂ := by
    rw [Category.assoc, ← H.map_comp, ha]
  have hb' : (e ≫ H.map p₂) ≫ H.map b = e ≫ H.map p₁ := by
    rw [Category.assoc, ← H.map_comp, hb]
  apply le_antisymm
  · apply le_kernelSubobject
    rw [← ha', ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
  · apply le_kernelSubobject
    rw [← hb', ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]

end AlgebraicGeometry.AlgebraicSpace.Quot
