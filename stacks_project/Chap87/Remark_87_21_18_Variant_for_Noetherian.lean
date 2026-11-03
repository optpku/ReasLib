/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.NoetherianLocalMorphismProperty.Cancellation
import StacksCheckRecall

/-!
# Cancellation of local WAdm^Noeth morphism properties

A local property of continuous maps of Noetherian adic rings with cancellation
induces cancellation for morphisms of locally Noetherian formal algebraic spaces.
The source remark repeats the consequent and cites the composition lemma;
we use the cancellation implication and geometric variant established by the
immediately preceding cancellation situation, lemma, and proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing
open AlgebraicGeometry.IsFormalAlgebraicSpace
open AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

universe u v

/- Remark 87.21.18 (Variant for Noetherian): A local property of continuous maps
of Noetherian adic rings with cancellation induces cancellation for morphisms of
locally Noetherian formal algebraic spaces, in each equivalent local test. -/

#check (TopologicalRing.Noetherian.HasCancellationProperty :
  (∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
      (B →+* A) → Prop) → Prop)

#check (TopologicalRing.Noetherian.HasCancellationProperty.of :
  ∀ (P : ∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
      (B →+* A) → Prop),
    (∀ {A B C : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B]
      [CommRing C] [TopologicalSpace C] [IsAdicRing C] [IsNoetherianRing C]
      (φ : B →+* A) (ψ : C →+* B),
      Continuous φ → Continuous ψ → P ψ → P (φ.comp ψ) → P φ) → Noetherian.HasCancellationProperty P)

