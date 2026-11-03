/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints

@[expose] public section

universe u v w

/- Definition 31.4.1: canonical embedded-associated, embedded-point, and embedded-component owners. -/

#check (@Ideal.torsionOf_map_eq_of_injective :
  {R : Type u} → [CommRing R] →
    {M : Type v} → [AddCommGroup M] → [Module R M] →
      {N : Type w} → [AddCommGroup N] → [Module R N] →
        {f : M →ₗ[R] N} → Function.Injective f → (m : M) →
          Ideal.torsionOf R N (f m) = Ideal.torsionOf R M m)
#check (@Ideal.IsAssociatedToModule :
  (R : Type u) → (M : Type v) → [CommRing R] → [AddCommGroup M] →
    [Module R M] → Ideal R → Prop)
#check (@associatedPrimesOfModule :
  (R : Type u) → (M : Type v) → [CommRing R] → [AddCommGroup M] →
    [Module R M] → Set (Ideal R))

