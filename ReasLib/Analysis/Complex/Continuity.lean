/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Continuity of complex-valued functions

For a map from a pseudometric space to `ℂ`, continuity at a point is equivalent
to continuity there of both real-valued coordinate functions. The reverse
implication uses the continuous linear equivalence between `ℂ` and `ℝ × ℝ`.
-/

@[expose] public section

namespace Complex

/-- A complex-valued map on a pseudo-metric space is continuous at a point if and only if
its real and imaginary parts are both continuous at that point. -/
theorem continuousAt_iff_re_im {X : Type*} [PseudoMetricSpace X]
    {f : X → ℂ} {c : X} :
    ContinuousAt f c ↔
      ContinuousAt (fun x => Complex.re (f x)) c ∧
      ContinuousAt (fun x => Complex.im (f x)) c := by
  constructor
  · intro h
    constructor
    · -- compose with the continuous real part
      simpa using! (Complex.continuous_re.continuousAt.comp (x := c) h)
    · -- compose with the continuous imaginary part
      simpa using! (Complex.continuous_im.continuousAt.comp (x := c) h)
  · rintro ⟨hre, him⟩
    -- combine the real and imaginary parts into a product
    have hprod :
        ContinuousAt (fun x => (Complex.re (f x), Complex.im (f x))) c :=
      hre.prodMk him
    have :
        ContinuousAt
          (fun x =>
            Complex.equivRealProdCLM.symm (Complex.re (f x), Complex.im (f x))) c :=
      (Complex.equivRealProdCLM.symm.continuousAt.comp (x := c) hprod)
    simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using this

end Complex
