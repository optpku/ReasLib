/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.EssentialFiniteness.Basic

@[expose] public section

/-!
# Catenarity of Finite-Type Algebras

This leaf gives the finite-type and essentially-finite-type closure API for
universal catenarity, including the canonical localization comparison attached
to an essentially finite type algebra.
-/

universe u v w

section

variable (A : Type u) {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The canonical localization witness for an essentially finite type algebra is ring-equivalent
to the target algebra. -/
@[stacks 0ECE "canonical localization witness"]
noncomputable def essFiniteType_witness_localization_ringEquiv [Algebra.EssFiniteType A B] :
    Localization (Algebra.EssFiniteType.submonoid A B) ≃+* B :=
  (IsLocalization.algEquiv (Algebra.EssFiniteType.submonoid A B)
    (Localization (Algebra.EssFiniteType.submonoid A B)) B).toRingEquiv

end
