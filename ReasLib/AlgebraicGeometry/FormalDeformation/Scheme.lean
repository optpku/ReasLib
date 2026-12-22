/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatScheme
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Deformation slices of schemes
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

noncomputable section

namespace FlatSchemeCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- A scheme over the residue field determines a flat scheme over the residue algebra. -/
def ofResidue (X : Scheme.{u}) (hX : X ⟶ Spec (CommRingCat.of k)) : FlatSchemeCat Λ k :=
  FlatSchemeCat.of (Λ := Λ) (k := k) (ArtinianLocalAlgCat.residue Λ k) X hX
    (inferInstanceAs (AlgebraicGeometry.Flat hX))

end FlatSchemeCat
