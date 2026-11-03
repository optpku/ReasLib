/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.Pointwise

open AlgebraicGeometry CategoryTheory

universe u

/- Remark 42.19.2: under Situation 42.7.1, if `X` is locally of finite type over `S` and
`k : ℤ`, there is a presentation
`⊕'_{δ(x)=k+1} K₁ᴹ(κ(x)) -∂→ ⊕'_{δ(x)=k} K₀ᴹ(κ(x)) → CH_k(X) → 0`.
Here `K₁ᴹ(κ(x)) = κ(x)ˣ` is the degree-one Milnor K-group of the residue field, `W_x`
is the reduced closure of `x`, and `∂(Σ f_x) = Σ (W_x ⟶ X)_* div(f_x)` in `Z_k(X)`,
which is identified with the primed `K₀ᴹ` product. Comparing with Definition 42.19.1
shows that this presents `CH_k(X)`. -/

