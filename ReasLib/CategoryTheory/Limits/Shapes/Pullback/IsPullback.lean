/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean
  StacksCore/CategoryTheory/Limits/Shapes/Pullback/IsPullback/BicartesianSq.lean
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import ReasLib.Tactic.StacksAttribute

/-! # Pullback squares for products and biproducts -/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

namespace IsPullback

/-- Pairing a pullback square with a compatible map into a monomorphism: if the square with sides
`fst, snd, ι, f` is a pullback, `ι'` is a monomorphism and `g' ≫ ι' = snd ≫ g`, then the square
with sides `(fst, g'), snd, ι × ι', (f, g)` is a pullback. -/
theorem prod_lift {P X Y Z X' Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y} {ι : X ⟶ Z} {f : Y ⟶ Z}
    (h : IsPullback fst snd ι f) {ι' : X' ⟶ Z'} [Mono ι'] {g' : P ⟶ X'} {g : Y ⟶ Z'}
    (w : g' ≫ ι' = snd ≫ g) [HasBinaryProduct X X'] [HasBinaryProduct Z Z'] :
    IsPullback (prod.lift fst g') snd (prod.map ι ι') (prod.lift f g) := by
  refine of_isLimit' ⟨by ext <;> simp [h.w, w]⟩ (PullbackCone.IsLimit.mk _
    (fun s => h.lift (s.fst ≫ prod.fst) s.snd (by simpa using s.condition =≫ prod.fst))
    (fun s => ?_) (fun s => by simp) (fun s m h₁ h₂ => h.hom_ext (by simp [← h₁]) (by simp [h₂])))
  ext
  · simp
  · rw [← cancel_mono ι']
    simpa [w] using (s.condition =≫ prod.snd).symm

end IsPullback

end CategoryTheory

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

namespace IsPullback

/-- Pairing a pullback square with a compatible map into a monomorphism: if the square with sides
`fst, snd, ι, f` is a pullback, `ι'` is a monomorphism and `g' ≫ ι' = snd ≫ g`, then the square
with sides `(fst, g'), snd, ι ⊕ ι', (f, g)` is a pullback. This is `IsPullback.prod_lift`
transported along `biprod.isoProd`. -/
theorem biprod_lift {P X Y Z X' Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y} {ι : X ⟶ Z} {f : Y ⟶ Z}
    (h : IsPullback fst snd ι f) {ι' : X' ⟶ Z'} [Mono ι'] {g' : P ⟶ X'} {g : Y ⟶ Z'}
    (w : g' ≫ ι' = snd ≫ g) [HasBinaryBiproduct X X'] [HasBinaryBiproduct Z Z'] :
    IsPullback (biprod.lift fst g') snd (biprod.map ι ι') (biprod.lift f g) := by
  refine (h.prod_lift w).of_iso (Iso.refl _) (biprod.isoProd X X').symm (Iso.refl _)
    (biprod.isoProd Z Z').symm ?_ ?_ ?_ ?_
  · ext <;> simp
  · simp
  · ext <;> simp
  · ext <;> simp

end IsPullback

end CategoryTheory
