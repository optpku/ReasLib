/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import stacks_project.Chap10.Example_10_35_23.MatrixAmbientIdeals
import StacksCheckRecall

/-!
The rank-one parametrization of the determinant component in Example 10.35.23.

The parameter ring and its maps are concrete data. The surrounding declarations record the
source-facing properties needed to identify the spectral image.

@stack 00GF
-/

@[expose] public section

open Matrix MvPolynomial PrimeSpectrum

universe u

noncomputable section

section

variable (k : Type u) [Field k]

/-- Helper for Chap10 Example 10 35 23: the polynomial parameter ring with coordinates
`u₀,u₁,v₀,v₁,z₀,z₁` used for the rank-one stratum. -/
abbrev matrixProductRankOneParamRing :=
  MvPolynomial (Fin 3 × Fin 2) k

/-- Helper for Chap10 Example 10 35 23: the ambient polynomial map for the parametrization
`X = u vᵀ` and `Y = (-v₁,v₀) zᵀ`. -/
def matrixProductRankOneParamEval :
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) k →+* matrixProductRankOneParamRing k :=
  MvPolynomial.eval₂Hom (C : k →+* matrixProductRankOneParamRing k) fun a ↦
    match a with
    | (0, i, j) => X ((0 : Fin 3), i) * X ((1 : Fin 3), j)
    | (1, 0, j) => -X ((1 : Fin 3), 1) * X ((2 : Fin 3), j)
    | (1, 1, j) => X ((1 : Fin 3), 0) * X ((2 : Fin 3), j)

end

@[stacks 00GF "rank-one ambient evaluation"]
#check @matrixProductRankOneParamEval

