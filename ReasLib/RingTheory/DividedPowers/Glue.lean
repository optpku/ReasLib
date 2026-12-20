/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Gluing Divided Power Structures

This module owns compatibility and gluing data for divided power structures on two ideals of a
commutative ring. It is independent of a chosen category of divided power rings.
-/

universe u

namespace DividedPowers

section

variable {A : Type u} [CommRing A] {I J : Ideal A}

/-- Two divided power structures agree on the intersection of their ideals. -/
@[stacks 07GQ "agreement on the intersection"]
abbrev agreeOnInf (γ : DividedPowers I) (δ : DividedPowers J) : Prop :=
  ∀ n : ℕ, ∀ ⦃x : A⦄, x ∈ I ⊓ J → γ.dpow n x = δ.dpow n x

/-- A divided power structure on the supremum ideal restricts to the given structures along
the identity ring map. -/
@[stacks 07GQ "compatibility on the supremum"]
abbrev compatibleOnSup (γ : DividedPowers I) (δ : DividedPowers J)
    (ε : DividedPowers (I ⊔ J)) : Prop :=
  IsDPMorphism γ ε (RingHom.id A) ∧ IsDPMorphism δ ε (RingHom.id A)

namespace Glue

/-- The convolution candidate for gluing divided powers on `I` and `J`. Outside `I ⊔ J` it is
extended by zero, as required by Mathlib's total `DividedPowers.dpow` convention. The internal
choice of a decomposition is hidden behind `dpow_eq_of_add`. -/
noncomputable def dpow (γ : DividedPowers I) (δ : DividedPowers J) : ℕ → A → A :=
  open scoped Classical in fun n x ↦ if hx : x ∈ I ⊔ J then
    -- These local witnesses are the concrete decomposition data required by the total operation;
    -- decomposition independence is exposed by `dpow_eq_of_add` and the uniqueness API below.
    let h := Submodule.mem_sup.mp hx
    let y := Classical.choose h
    let h' := (Classical.choose_spec h).2
    let z := Classical.choose h'
    (Finset.antidiagonal n).sum fun k ↦ γ.dpow k.1 y * δ.dpow k.2 z
  else 0

end Glue

end

end DividedPowers
