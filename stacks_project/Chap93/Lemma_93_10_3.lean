/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SchemeMorphism.ExactSequence
import StacksCheckRecall

/-! # The canonical infinitesimal exact sequence of a morphism of schemes -/

open CategoryTheory AlgebraicGeometry

universe u
variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (hX : X ⟶ Spec (CommRingCat.of k)) (hY : Y ⟶ Spec (CommRingCat.of k))
variable (hf : f ≫ hY = hX)

/- Lemma 93.10.3 (1) -/

/- Lemma 93.10.3 (2) -/

/- Lemma 93.10.3 (3) -/

/- Lemma 93.10.3 (4) -/

/- Lemma 93.10.3 (5) -/

