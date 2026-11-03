/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints
public import ReasLib.RingTheory.Invariant.Ideal

@[expose] public section

/-!
# Invariant ideals and fixed points of quotients

This leaf owns the quotient-side construction for a group action on a commutative ring.  The
stability proof is an explicit input because it is proof-dependent data; the resulting action is
named and reusable, but is not registered as a global instance for every arbitrary proof.
Finite-group spectral consequences for the induced fixed-points map live in the companion
`Invariant.Quotient.Spectrum` leaf.
@stack 09EG
-/

open PrimeSpectrum
open scoped Pointwise

universe u v

namespace Ideal

variable {R : Type u} {G : Type v} [CommRing R] [Group G] [MulSemiringAction G R]

namespace Quotient

-- Proof strategy: rewrite `hI g` using `Ideal.pointwise_smul_def`, then apply
-- `Ideal.map_le_iff_le_comap` to the resulting equality of the image of `I` with `I`.

-- Proof strategy: unfold `smulHom` and apply the representative computation rule
-- `Ideal.quotientMap_mk`; the underlying action ring hom sends `x` to `g • x` definitionally.

-- Proof strategy: use `Ideal.Quotient.ringHom_ext` and evaluate both maps on
-- `Ideal.Quotient.mk I x`; rewrite with `smulHom_mk` and `one_smul`.

-- Proof strategy: use `Ideal.Quotient.ringHom_ext`, evaluate on quotient representatives, rewrite
-- all three occurrences with `smulHom_mk`, and finish with `mul_smul`.

section FixedPoints

variable (I : Ideal R) (hI : I.IsStable G)

-- Proof strategy: introduce `x` and its comap membership, apply `Subtype.ext`, unfold the
-- underlying map of `mkHom`, and use `Ideal.Quotient.eq_zero_iff_mem` for the representative `x`.

-- Proof strategy: unfold `fixedPointsMap` and rewrite the quotient lift on a representative with
-- `Ideal.Quotient.lift_mk`; coercion from the target fixed-point subtype then exposes `mkHom`.

-- Proof strategy: extensionality on `x : FixedPoints.subring R G`, apply `Subtype.ext`, and use
-- `fixedPointsMap_mk`; both sides then reduce to `Ideal.Quotient.mk I x`.

end FixedPoints

namespace FixedPoints

-- Proof strategy: prove both inclusions.  For a kernel element, choose a fixed-subring
-- representative with `Ideal.Quotient.mk_surjective`, coerce its zero image from the fixed
-- subring of `R ⧸ I` to `R ⧸ I`, rewrite using `fixedPointsMap_mk`, and translate vanishing back
-- through `Ideal.Quotient.eq_zero_iff_mem`; this is exactly membership in the source comap ideal.

-- Proof strategy: apply `RingHom.injective_iff_ker_eq_bot` and discharge the kernel equality with
-- `map_ker I hI`.

end FixedPoints

end Quotient

end Ideal
