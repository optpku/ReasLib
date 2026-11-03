/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.RigSmooth

/-!
# Perturbations of rig-smooth completed quotient presentations

Sufficiently high-order perturbations of the generators and relations of a
rig-smooth quotient of a completed polynomial ring yield isomorphic algebras.
-/

@[expose] public section

universe u

namespace Algebra.NaiveCotangent.Adic

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
variable {ι κ τ : Type u} [Fintype ι] [Fintype κ] [Fintype τ]

end Algebra.NaiveCotangent.Adic
