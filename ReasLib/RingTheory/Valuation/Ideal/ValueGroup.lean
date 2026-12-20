/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Ideal
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ideals of a Valuation Ring and Its Value Group

@stack 00IH

The ideal lattice of a valuation ring is identified with order ideals in the integral cone of its
canonical value group.
-/

universe u

namespace ValuationRing

/-- The integral cone `Γ_{≤ 1}` in the multiplicatively written canonical value group of a
valuation ring, including the zero value. -/
abbrev IntegralCone (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A] :=
  {gamma : ValueGroup A (FractionRing A) // gamma ≤ (1 : ValueGroup A (FractionRing A))}

/-- The canonical valuation of a ring element, regarded as a value in the integral cone. -/
noncomputable def integralValue
    (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A] (a : A) : IntegralCone A :=
  ⟨valuation A (FractionRing A) (algebraMap A (FractionRing A) a),
    (mem_integer_iff A (FractionRing A) _).mpr ⟨a, rfl⟩⟩

/-- The value in the integral cone has the canonical valuation as its underlying value. -/
@[simp]
theorem integralValue_val
    (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A] (a : A) :
    (integralValue A a).val = valuation A (FractionRing A) (algebraMap A (FractionRing A) a) :=
  rfl

end ValuationRing

namespace Order.Ideal

/-- The multiplicative form of primality for an order ideal in the integral cone of a valuation
ring's canonical value group. -/
def IsValuationPrime
    (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    (J : Order.Ideal (ValuationRing.IntegralCone A)) : Prop :=
  (⟨1, le_rfl⟩ : ValuationRing.IntegralCone A) ∉ J ∧
    ∀ ⦃gamma delta : ValuationRing.ValueGroup A (FractionRing A)⦄,
      ∀ hgamma : gamma ≤ 1, ∀ hdelta : delta ≤ 1,
        (⟨gamma * delta, mul_le_one' hgamma hdelta⟩ : ValuationRing.IntegralCone A) ∈ J →
          (⟨gamma, hgamma⟩ : ValuationRing.IntegralCone A) ∈ J ∨
            (⟨delta, hdelta⟩ : ValuationRing.IntegralCone A) ∈ J

end Order.Ideal

namespace ValuationRing

end ValuationRing
