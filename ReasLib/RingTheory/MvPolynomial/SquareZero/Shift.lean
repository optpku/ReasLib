/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.Algebra.Module.CountablyGenerated.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Finiteness.Projective.CountablyGenerated
public import ReasLib.RingTheory.Flatness.MittagLeffler
public import ReasLib.RingTheory.Ideal.AssociatedPrime.AutoAssociated
public import ReasLib.RingTheory.MvPolynomial.SquareZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# The square-zero shift counterexample

@stack 05GR

This file owns the explicit countable shift over the square-zero polynomial quotient. Its cokernel
is the standard countably generated flat module that is neither projective nor Mittag-Leffler.
-/

@[expose] public section

open IsLocalRing

universe u

namespace MvPolynomial.SquareZero.Shift

section Data

variable (k : Type u) [CommRing k]

/-- The square-zero coefficient ring in Example 15.15.5. -/
@[stacks 05GR "square-zero coefficient ring"]
abbrev Ring := MvPolynomial.SquareZero.Quotient (σ := ℕ) (k := k)

/-- The countably generated free module in Example 15.15.5. -/
@[stacks 05GR "countable free module"]
abbrev Free := ℕ →₀ Ring k

/-- The image of the `i`-th polynomial variable in the square-zero quotient. -/
@[stacks 05GR "square-zero variable"]
noncomputable abbrev generator (i : ℕ) : Ring k :=
  MvPolynomial.SquareZero.generator (σ := ℕ) (k := k) i

/-- The family `e_i - x_i e_{i+1}` defining the square-zero shift. -/
@[stacks 05GR "shift family"]
noncomputable def family (i : ℕ) : Free k :=
  Finsupp.single i 1 - Finsupp.single (i + 1) (generator k i)

/-- Example 15.15.5: the linear map `e_i ↦ e_i - x_i e_{i+1}` on the countable free module. -/
@[stacks 05GR "Example 15.15.5, shift map"]
noncomputable def map : Free k →ₗ[Ring k] Free k :=
  Finsupp.linearCombination (Ring k) (family k)

/-- The cokernel of the explicit square-zero shift. -/
@[stacks 05GR "square-zero shift cokernel"]
abbrev Cokernel := Free k ⧸ LinearMap.range (map k)

-- Proof strategy: unfold `map` and `family`, rewrite with
-- `Finsupp.linearCombination_single`, and check the resulting scalar multiple of the difference
-- of two singleton vectors coordinatewise.

end Data

variable (k : Type u) [Field k]

-- Proof strategy: use `generator k 0` as the weak-association witness.  Show that the radical of
-- its torsion ideal is `maximalIdeal (Ring k)` using the square-zero generator relations and the
-- nonvanishing of finite products of distinct generators; then rewrite
-- `isAutoAssociatedRing_iff` and identify the unique minimal prime.

-- Proof strategy: derive the triangular coordinate formulas: coordinate zero is unchanged and
-- coordinate `n + 1` is `l (n + 1) - generator k n * l n`.  If `map k l = 0`, induct on `n` to
-- show every coefficient of the finitely supported vector `l` is zero.

-- Proof strategy: obtain the annihilator property from the canonical
-- `ring_isAutoAssociated` instance and
-- `IsAutoAssociatedRing.annihilator_ne_bot_of_fg_of_ne_top`, then apply
-- `LinearMap.UniversallyInjective.iff_injective_of_projective_of_annihilator` to `injective k`;
-- both Finsupp modules are free and hence projective.

-- Proof strategy: `map_single` differs from the identity by a singleton whose coefficient is a
-- generator in the maximal ideal.  Extend this by Finsupp induction, show the induced quotient map
-- is `LinearMap.id` on quotient representatives, and conclude bijectivity.

-- Proof strategy: a preimage of the zeroth basis vector would satisfy
-- `l (n + 1) = generator k n * l n`, so its coefficients are successive finite prefix products
-- of distinct generators.  These products are nonzero in the square-zero quotient, contradicting
-- finite support.

-- Proof strategy: from a hypothetical retraction, take its projective kernel complement.  The
-- quotient computations force that kernel into `maximalIdeal (Ring k) • ⊤`; projectivity over the
-- local ring makes it free, so the basis-coordinate Nakayama argument makes it subsingleton.  The
-- retraction would then make `map k` surjective, contradicting `not_surjective k`.

-- Proof strategy: apply the canonical cokernel-flatness criterion for a universally injective map
-- between flat modules to `universallyInjective k`; the source and target Finsupp modules are free.

-- Proof strategy: use the countable standard basis of `Free k` and descend its generating family
-- through the canonical quotient map onto `Cokernel k`.

-- Proof strategy: if the cokernel were projective, the canonical exact sequence from `map k` and
-- `injective k` would split, producing a linear retraction of `map k`; contradict `not_split k`.

-- Proof strategy: combine `cokernel_flat k` and `cokernel_countablyGenerated k` with the theorem
-- that a countably generated flat Mittag-Leffler module is projective, contradicting
-- `cokernel_not_projective k`.

end MvPolynomial.SquareZero.Shift
