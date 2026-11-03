/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.KernelPair
import StacksCheckRecall

/-!
# Kernel-pair presentations of deformation functors

The kernel pair of a morphism from a deformation functor to a deformation category is
again a deformation functor, and its tangent space fits into an exact sequence
`0 ⟶ Inf(F) ⟶ T(R) ⟶ TU × TU`.
-/

@[expose] public section

open CategoryTheory Functor ArtinianLocalAlgCat

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.26.2 (1): the kernel pair of a morphism from a deformation functor to a
 deformation category is a deformation functor. -/

/- Lemma 90.26.2 (2): the canonical tangent sequence is exact, beginning with an
 injective map from the infinitesimal automorphisms of the deformation category. -/

