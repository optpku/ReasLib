/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Trivial divided powers in crystalline geometry

If a scheme morphism kills the base ideal, its pullback on affine
sections preserves divided powers when the target ideal has the
zero divided-power structure. The module also proves that a morphism
of crystalline objects is determined by its two component maps, on
the sources and on the thickenings.
-/

open AlgebraicGeometry CategoryTheory

@[expose] public section

universe u

private theorem trivialCrystalline_isDPMorphism_to_bot {Y Z : Scheme.{u}}
    (J : Z.IdealSheafData) (δ : ∀ V : Z.affineOpens, DividedPowers (J.ideal V))
    (f : Y ⟶ Z) (hJ : J ≤ f.ker) (V : Z.affineOpens) (W : Y.affineOpens)
    (hVW : W.1 ≤ f ⁻¹ᵁ V.1) :
    (δ V).IsDPMorphism (dividedPowersBot _) (f.appLE V W hVW).hom := by
  have hzero (a : Γ(Z, V)) (ha : a ∈ J.ideal V) :
      (f.appLE V W hVW).hom a = 0 := by
    have ha' := RingHom.mem_ker.mp (f.ideal_ker_le V (hJ V ha))
    simpa only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, map_zero]
      using congrArg (Y.presheaf.map (homOfLE hVW).op).hom ha'
  apply (DividedPowers.isDPMorphism_iff _ _ _).2
  refine ⟨?_, ?_⟩
  · change (J.ideal V).map (f.appLE V W hVW).hom ≤ ⊥
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.mem_bot.mpr (hzero a ha)
  · intro n hn a ha
    rw [hzero a ha, (dividedPowersBot _).dpow_eval_zero hn,
      hzero _ ((δ V).dpow_mem hn ha)]

private theorem trivialCrystalline_hom_ext {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    {A B : CrystallineObject S I γ h_compatible X x₀}
    (f g : CrystallineObject.Hom A B) (hs : f.source = g.source)
    (ht : f.thickening = g.thickening) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  rfl

end
