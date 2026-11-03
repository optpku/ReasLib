/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SchemeMorphism.RimSchlessinger
import StacksCheckRecall

/-!
# Rim-Schlessinger condition for morphisms of schemes

The cofibered category `F` of pairs `(A, X ⟶ Y)` from Example 93.10.1 satisfies
(RS). Consequently each residue-fibre slice `Def_{X ⟶ Y}` is a deformation
category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

variable (X Y : Scheme.{u}) (f : X ⟶ Y)
  (hX : X ⟶ Spec (CommRingCat.of k)) (hY : Y ⟶ Spec (CommRingCat.of k))
  (hf : f ≫ hY = hX)

/- Lemma 93.10.2 (1)
Example 93.10.1 satisfies the Rim-Schlessinger condition (RS). -/

/- Lemma 93.10.2 (2)
The residue-object slice of any morphism of schemes over k is a deformation category. -/

