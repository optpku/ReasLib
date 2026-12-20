/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import ReasLib.AlgebraicGeometry.RootsOfUnity.CoordinateRing
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec

/-!
# The affine scheme of roots of unity

This module constructs the integral affine scheme of roots of unity and identifies its
functor of points with roots of unity in global sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.RootsOfUnity

/-- The affine roots-of-unity scheme over `Spec(ULift ℤ)`. -/
def overInt (n : ℕ) : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
  Scheme.OverSpec.affine
    (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (coordinateRing.{u} n)))

/-- The underlying scheme of `overInt n` is `Spec(coordinateRing n)`. -/
theorem overInt_left (n : ℕ) :
    (overInt.{u} n).left = Spec (CommRingCat.of (coordinateRing.{u} n)) := rfl

namespace HomOver

/-- Evaluation at a chosen root annihilates the defining roots-of-unity relation. -/
private theorem pointEvaluation_descends (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (ζ : rootsOfUnity n Γ(T.left, ⊤)) :
    ∀ p ∈ relationIdeal n,
      Polynomial.eval₂RingHom (Scheme.OverSpec.baseRingHom T).hom ζ.val.val p = 0 := by
  intro p hp
  rcases (Ideal.mem_span_singleton.mp (by simpa [relationIdeal] using hp)) with ⟨q, rfl⟩
  simp [(mem_rootsOfUnity' n ζ.val).mp ζ.prop]

/-- The coordinate-ring map classified by a root of unity in global sections. -/
def ringHomOfRoot (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (ζ : rootsOfUnity n Γ(T.left, ⊤)) : coordinateRing.{u} n →+* Γ(T.left, ⊤) :=
  Ideal.Quotient.lift (relationIdeal n)
    (Polynomial.eval₂RingHom (Scheme.OverSpec.baseRingHom T).hom ζ.val.val)
    (by
      intro p hp
      rcases (Ideal.mem_span_singleton.mp (by simpa [relationIdeal] using hp)) with ⟨q, rfl⟩
      simp [(mem_rootsOfUnity' n ζ.val).mp ζ.prop])

/-- The classified coordinate-ring map sends the universal coordinate to the chosen root. -/
theorem ringHomOfRoot_generator (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (ζ : rootsOfUnity n Γ(T.left, ⊤)) :
    ringHomOfRoot n T ζ (generator.{u} n) = ζ.val.val := by
  simp [ringHomOfRoot, generator]

/-- The coordinate-ring map of a root is compatible with the maps from `ULift ℤ`. -/
private theorem pointMorphism_over (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (ζ : rootsOfUnity n Γ(T.left, ⊤)) :
    CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (coordinateRing.{u} n)) ≫
        CommRingCat.ofHom (ringHomOfRoot n T ζ) = Scheme.OverSpec.baseRingHom T :=
  CommRingCat.isInitial.hom_ext _ _

end HomOver
end AlgebraicGeometry.RootsOfUnity
