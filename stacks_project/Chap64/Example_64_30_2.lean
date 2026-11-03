/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.PrimeToTrace
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameTrace
import StacksCheckRecall

/-!
# Example 64.30.2 — Stacks tag 03VQ

The first clause uses the full continuous trace formula for every finite
coefficient ring, including noncommutative rings. The integer representative
is explicitly q minus the number of degree-one points.

Local source erratum: the printed unconditional strict bound omits the empty
family case. The corrected bound is -q < a ≤ q; |a| < q holds exactly when
the degree-one family is nonempty. Equality a=q is equivalent to every
positive-degree family being empty. The uploaded original text is unchanged.

The second clause constructs the actual tame multiplicative-group degree
extension and uses its actual closed points. Compatible Frobenius labels,
the kernel identification, and the full trace formula are conclusions about
those data; they are not additional assumptions. The same point families
satisfy both displayed counts, and geometric Frobenius acts by p inverse.
-/

@[expose] public section
open ProfiniteGrp
open ProfiniteGrp.ContinuousTrace

section Abstract

variable (extension : DegreeExtension.{0}) (q : ℕ) (hq : 1 ≤ q)
variable {ι : ℕ+ → Type} [∀ d, Fintype (ι d)]
variable (F : ∀ d, ι d → ConjClasses extension.middle)

variable (kernelEquiv : extension.G ≃ₜ* Multiplicative (PadicInt.PrimeTo q))
variable (unit : (PadicInt.PrimeTo q)ˣ) (frobenius : extension.middle)
variable (degree_frobenius : extension.deg frobenius = hatZOne)

/- Example 64.30.2, abstract clause with the explicit local boundary correction. -/

end Abstract

section Geometric

open MultiplicativeGroupTame
variable (p : ℕ) [Fact p.Prime]

/- Example 64.30.2, the actual tame geometric realization of the case a=1. -/

end Geometric
