/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication
public import ReasLib.RingTheory.Unramified.TensorSquare
import ReasLib.Tactic.StacksAttribute
meta import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit-proof API for weakly etale algebras

Mathlib owns `Algebra.WeaklyEtale` and its canonical typeclass instances.  This file adds a small
explicit-proof interface for downstream arguments where installing a local instance would obscure
the mathematical dependency.
@stack 092B
@stack 092H
@stack 092J
@stack 092M
-/

@[expose] public section

universe u v

namespace Algebra.WeaklyEtale

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

add_to_stacks 092B "explicit module-flatness projection" Algebra.WeaklyEtale.flat

/-- An explicit weakly etale witness supplies flatness of the shared tensor-square multiplication
map. -/
@[stacks 092B "explicit tensor-square flatness projection"]
theorem tensorSquare_flat (h : Algebra.WeaklyEtale R S) :
    (Algebra.tensorSquareMultiplication R S).Flat := by
  let : Algebra.WeaklyEtale R S := h
  simpa only [Algebra.tensorSquareMultiplication] using
    Algebra.WeaklyEtale.flat_lmul' R S

/-- The algebra map of a weakly etale algebra is flat. -/
@[stacks 092B "explicit algebra-map flatness projection"]
theorem algebraMap_flat (h : Algebra.WeaklyEtale R S) : (algebraMap R S).Flat :=
  RingHom.flat_algebraMap_iff.mpr (@Algebra.WeaklyEtale.flat R S _ _ _ h)

/-- A weakly etale algebra is formally unramified, in explicit-witness form. -/
@[stacks 092M "weakly etale algebras are formally unramified"]
theorem formallyUnramified (h : Algebra.WeaklyEtale R S) :
    Algebra.FormallyUnramified R S :=
  Algebra.FormallyUnramified.of_tensorSquareMul_flat (tensorSquare_flat h)

-- Mathlib already registers both results with the comment "(2)". Keep the
-- more specific descriptions alongside those references on the same proofs.
run_cmd Mathlib.CrossRef.addTagEntry ``Algebra.WeaklyEtale.instTensorProduct .stacks "092H" "weakly etale base change"

run_cmd Mathlib.CrossRef.addTagEntry ``Algebra.WeaklyEtale.trans .stacks "092J" "composition of weakly etale maps"

end Algebra.WeaklyEtale
