/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

section

variable {S : Scheme.{u}} (G : GroupoidScheme S)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (tSharp : A →+* B)
  (eU : Spec (CommRingCat.of A) ≅ G.U.left) (eR : Spec (CommRingCat.of B) ≅ G.R.left)
  (h_source : eR.hom ≫ G.s.left =
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ eU.hom)
  (h_target : eR.hom ≫ G.t.left = Spec.map (CommRingCat.ofHom tSharp) ≫ eU.hom)
  [IsFiniteLocallyFree G.s.left] [IsFiniteLocallyFree G.t.left]

/- Lemma 39.23.6 (1): the map from the object scheme to the invariant spectrum is
surjective on underlying points. -/

variable (u₀ u₁ : G.U.left)

/- Lemma 39.23.6 (2): two underlying points have the same image in the invariant spectrum
exactly when they are joined by an arrow with the stated target and source. -/

variable {k : Type u} [Field k] [IsAlgClosed k]

/- Lemma 39.23.6 (3): over an algebraically closed field, restriction from object-ring
points to invariant-ring points is surjective. -/

variable (a₀ a₁ : A →+* k)

/- Lemma 39.23.6 (4): over an algebraically closed field, two object-ring points restrict
equally exactly when they are the target and source restrictions of an arrow-ring point. -/

end

end AlgebraicGeometry.GroupoidScheme
