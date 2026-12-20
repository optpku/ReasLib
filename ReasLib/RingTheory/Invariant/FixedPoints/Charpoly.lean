/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints

@[expose] public section

/-!
# Orbit-polynomial coefficients in fixed-point subrings

This leaf records the coefficient-level descent of the finite orbit polynomial.  The ambient
polynomial and its product presentation remain the canonical Mathlib objects; the bundled
coefficient is the reusable bridge to `FixedPoints.subring` and to ideals of that subring.

@stack 0H34
-/

universe u v

namespace FixedPoints

variable {R : Type u} [CommRing R]

/-- The `n`th coefficient of the finite orbit polynomial, bundled as a fixed element.

The fixedness proof is supplied by `MulSemiringAction.smul_coeff_charpoly`, so the datum is
canonical and does not depend on a chosen representative or on a chapter-local construction. -/
@[stacks 0H34 "orbit-polynomial coefficient in the fixed subring"]
noncomputable def charpolyCoeff (G : Type v) [Group G] [MulSemiringAction G R] [Fintype G]
    (x : R) (n : ℕ) : FixedPoints.subring R G :=
  ⟨(MulSemiringAction.charpoly G x).coeff n,
    fun g ↦ MulSemiringAction.smul_coeff_charpoly x n g⟩

-- Proof strategy: unfold `charpolyCoeff`; coercion from the fixed-point subtype returns the
-- first component of its defining pair, so the result is definitional.

-- Proof strategy: use the second component of `charpolyCoeff G x n`, whose fixedness witness is
-- `MulSemiringAction.smul_coeff_charpoly x n`; rewrite coercions with `coe_charpolyCoeff`.

-- Proof strategy: unfold `Ideal.map` as the ideal span of the image of `J` and use
-- `Submodule.span_induction` to write `x` as a finite sum of terms `f * b`, with `f : J` fixed
-- by `G`.  Strengthen the induction statement to coefficientwise congruence modulo `J` between
-- the orbit polynomials before and after adjoining one such term.  Expand
-- `∏ g : G, (X - C (g • (y - f * b)))` over `Finset.powerset`; every nonconstant correction has
-- a factor `f ^ i`, hence its bundled fixed coefficient lies in `J`, while the constant part is
-- the orbit polynomial of `y`.  The base polynomial at `0` is `X ^ Fintype.card G`; use `hn` and
-- `Polynomial.coeff_X_pow` to remove its leading coefficient, and use
-- `MulSemiringAction.smul_coeff_charpoly` to bundle every coefficient in the fixed subring.

end FixedPoints
