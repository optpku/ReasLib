/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Coordinatewise convergence in the complex plane

A complex-valued map converges along a filter exactly when its real and
imaginary parts converge to the corresponding coordinates of its limit.
The proof uses the continuous linear equivalence between `ℂ` and
`ℝ × ℝ` and the convergence criterion for products.
-/

@[expose] public section

/-- A complex-valued function converges along a filter exactly when its real
and imaginary parts converge to the corresponding parts of the limit. -/
theorem Complex.tendsto_iff_re_im {ι : Type*} {F : Filter ι} {z : ι → ℂ} {p : ℂ} :
    Filter.Tendsto z F (nhds p) ↔
      Filter.Tendsto (fun i => (z i).re) F (nhds p.re) ∧
        Filter.Tendsto (fun i => (z i).im) F (nhds p.im) := by
  constructor
  · intro hz
    have hz' :
        Filter.Tendsto (fun i => Complex.equivRealProdCLM (z i))
          F (nhds (Complex.equivRealProdCLM p)) :=
      (Complex.equivRealProdCLM.continuous.tendsto p).comp hz
    have hprod :=
      (Prod.tendsto_iff
        (seq := fun i => Complex.equivRealProdCLM (z i))
        (f := F) (p := Complex.equivRealProdCLM p)).mp hz'
    exact ⟨hprod.1, hprod.2⟩
  · rintro ⟨hre, him⟩
    have hprod :
        Filter.Tendsto (fun i => Complex.equivRealProdCLM (z i))
          F (nhds (Complex.equivRealProdCLM p)) :=
      (Prod.tendsto_iff
        (seq := fun i => Complex.equivRealProdCLM (z i))
        (f := F) (p := Complex.equivRealProdCLM p)).mpr ⟨hre, him⟩
    have hz :=
      (Complex.equivRealProdCLM.symm.continuous.tendsto
        (Complex.equivRealProdCLM p)).comp hprod
    simpa using! hz
