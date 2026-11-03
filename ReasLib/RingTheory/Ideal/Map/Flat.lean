/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Map
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat extension of ideals

This leaf owns the finite-intersection API for ideal extension along a flat
module or flat algebra.  The bundled `InfTopHom` is the reusable object for
later finite-infimum arguments; the Chapter 10 file is only a tagged recall.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Ideal

section Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]

/- Proof strategy: identify the product of the two quotient-tensor maps with
the tensor of `R → R ⧸ I × R ⧸ J`, use flatness to compute its kernel, and
rewrite the resulting image as `(I ⊓ J) • ⊤`. -/

end Module

section Algebra

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [Module.Flat R S]

/- Proof strategy: specialize the flat-module intersection theorem to `S`
and rewrite every ideal multiple of `⊤` with `Ideal.smul_top_eq_map`. -/

/- Proof strategy: unfold `mapInfTopHom`; its `toFun` field is definitionally
the ordinary extension map. -/

end Algebra

end Ideal
