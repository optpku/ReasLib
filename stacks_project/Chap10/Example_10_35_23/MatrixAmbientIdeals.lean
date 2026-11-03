/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import stacks_project.Chap10.Example_10_35_23.CoordinateRings

/-!
# Ambient matrix ideals for Example 10.35.23

@stack 00GF

The ambient ideals, coordinate embeddings, support statements, kernel equalities, and primality
conditions remain explicit; proof obligations are deferred at the statement stage.
-/

@[expose] public section

open Matrix MvPolynomial PrimeSpectrum

universe u

noncomputable section

section

variable (k : Type u) [Field k]

/-- Helper for Example 10.35.23: the ambient ideal cutting out the `Y = 0` stratum before
passing to the quotient coordinate ring. -/
def matrixProductAmbientYIdeal :
    Ideal (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k) :=
  Ideal.span <| Set.range fun ij : Fin 2 × Fin 2 ↦
    (matrixProductPolynomialMatrix k 1) ij.1 ij.2

/-- Helper for Example 10.35.23: the ambient ideal cutting out the `X = 0` stratum before
passing to the quotient coordinate ring. -/
def matrixProductAmbientXIdeal :
    Ideal (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k) :=
  Ideal.span <| Set.range fun ij : Fin 2 × Fin 2 ↦
    (matrixProductPolynomialMatrix k 0) ij.1 ij.2

/-- Helper for Example 10.35.23: the embedding of the `X`-coordinates into the ambient polynomial
ring of `(X, Y)`. -/
def matrixProductXVariableEmbedding :
    Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2 := fun ij ↦ (0, ij.1, ij.2)

/-- Helper for Example 10.35.23: the embedding of the `Y`-coordinates into the ambient polynomial
ring of `(X, Y)`. -/
def matrixProductYVariableEmbedding :
    Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2 := fun ij ↦ (1, ij.1, ij.2)

end

