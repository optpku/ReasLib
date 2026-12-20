/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Probability.Kernel.Composition.Comp
public import ReasLib.Probability.Kernel.Consistency
public import ReasLib.Probability.Kernel.MeasureComp

/-!
# Markov semigroups

A Markov semigroup has an identity kernel at time zero and satisfies the
Chapman–Kolmogorov composition law. Restriction to an additive time submonoid
preserves the semigroup laws, and on commutative time the kernels commute.
The module proves consistency for kernels indexed by time differences and
constructs a discrete-time semigroup from the powers of a Markov kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14 and 17.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u v

section

variable {I : Type v} [AddMonoid I]
variable {E : Type u} [MeasurableSpace E]

/-- A family `κ : I → Kernel E E` of stochastic kernels is a Markov semigroup if
`κ 0 = Kernel.id` and the Chapman–Kolmogorov equation `κ t ∘ₖ κ s = κ (s + t)`
holds for all `s t : I`. Composition applies `κ s` first. -/
class IsMarkovSemigroup (κ : I → Kernel E E) : Prop where
  /-- Each time slice of a Markov semigroup is a stochastic kernel. -/
  isMarkovKernel : ∀ t : I, IsMarkovKernel (κ t)
  /-- The time-zero kernel is the identity kernel `ω ↦ δ_ω`. -/
  zero_eq : κ 0 = Kernel.id
  /-- Chapman–Kolmogorov in mathlib's composition order. -/
  comp_eq : ∀ s t : I, κ t ∘ₖ κ s = κ (s + t)

/-- Restriction of a time-indexed kernel family to an additive submonoid evaluates the
original kernel at the underlying time. -/
@[expose] def ProbabilityTheory.Kernel.restrictTime
    (κ : I → Kernel E E) (S : AddSubmonoid I) : S → Kernel E E :=
  fun t ↦ κ t.1

/-- Evaluating the restricted kernel family at a submonoid time gives the original kernel
at that time. -/
@[simp] theorem ProbabilityTheory.Kernel.restrictTime_apply
    (κ : I → Kernel E E) (S : AddSubmonoid I) (t : S) :
    Kernel.restrictTime κ S t = κ t.1 :=
  rfl

namespace IsMarkovSemigroup

/-- Restriction to an additive submonoid preserves stochasticity, the time-zero identity,
and the Chapman–Kolmogorov law. -/
instance instRestrictTime (κ : I → Kernel E E) (S : AddSubmonoid I)
    [hκ : IsMarkovSemigroup κ] : IsMarkovSemigroup (Kernel.restrictTime κ S) where
  isMarkovKernel t := hκ.isMarkovKernel t.1
  zero_eq := hκ.zero_eq
  comp_eq s t := hκ.comp_eq s.1 t.1

/-- Every time slice of a Markov semigroup is a stochastic kernel. -/
instance instIsMarkovKernel (κ : I → Kernel E E) [hκ : IsMarkovSemigroup κ] (t : I) :
    IsMarkovKernel (κ t) :=
  hκ.isMarkovKernel t

section

variable {I : Type v} [AddCommMonoid I]
variable {κ : I → Kernel E E}

-- Apply the composition law at `(s, t)` and `(t, s)`, using commutativity of addition.
/-- In a commutative time semigroup, the kernels of a Markov semigroup commute under composition. -/
theorem comp_comm (hκ : IsMarkovSemigroup κ) (s t : I) :
    κ t ∘ₖ κ s = κ s ∘ₖ κ t :=
  calc
    κ t ∘ₖ κ s = κ (s + t) := hκ.comp_eq s t
    _ = κ (t + s) := congrArg κ (add_comm s t)
    _ = κ s ∘ₖ κ t := (hκ.comp_eq t s).symm

end

/-- For a Markov semigroup `κ` on partially ordered time with ordered subtraction,
the time-difference kernels `κ (t - s)` form a consistent family on strict pairs `s < t`. -/
theorem time_difference_kernels_consistent
    {I : Type u} {E : Type v} [AddCommMonoid I] [PartialOrder I] [ExistsAddOfLE I]
    [AddLeftMono I] [Sub I] [OrderedSub I] [MeasurableSpace E]
    {κ : I → Kernel E E} (hκ : IsMarkovSemigroup κ) :
    IsConsistentKernelFamily (fun {s t} _ ↦ κ (t - s)) :=
  IsConsistentKernelFamily.time_difference_of_chapman_kolmogorov κ hκ.comp_eq

end IsMarkovSemigroup

end

namespace ProbabilityTheory.IsMarkovSemigroup

/-- The natural powers of a Markov endokernel form a discrete-time Markov semigroup. Each
power is stochastic, the zeroth power is the identity, and composition adds the exponents. -/
instance instKernelPowers {E : Type u} [MeasurableSpace E]
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁] :
    IsMarkovSemigroup (fun n : ℕ ↦ κ₁ ^ n) where
  isMarkovKernel := Kernel.instIsMarkovKernelPow κ₁
  zero_eq := pow_zero κ₁
  comp_eq s t := by
    rw [Nat.add_comm s t, Kernel.pow_add]

end ProbabilityTheory.IsMarkovSemigroup
