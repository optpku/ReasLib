/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.Vanishing
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
noncomputable section
universe u

namespace AlgebraicGeometry.IsBlowup

/- Lemma 51.22.4 (1). If `d(Gr_I(A)) ≥ 1` and `q ≥ q(Gr_I(A))`, then the
degree-`d(Gr_I(A))` cohomology of `p^*M(q)` vanishes. -/

/- Lemma 51.22.4 (2). If `d(Gr_I(A)) ≥ 2` and `q ≥ q(Gr_I(A))`, then the
degree-`d(Gr_I(A)) - 1` cohomology of `p^*M(q)` vanishes. -/

/- Lemma 51.22.4 (3). In an intermediate positive degree, the canonical
transition by `(d(Gr_I(A)) - 1 - i)c` induces the zero map on cohomology. -/

/- Lemma 51.22.4 (4). If `i = 0`, `d ∈ {0, 1}`, and `q ≥ q₀`, there is a
surjection `I ^ q M ⟶ H⁰(X, p^*M(q))`.

Operator-authorized local erratum: replace the displayed `I ^ q M` by
`I ^ q ⊗[A] M`. The original uploaded text is retained unchanged. The proof
uses `(I ^ q / I ^ (q + n))` on a free `A / I ^ n` presentation, which induces
this tensor map. It does not descend to the product submodule in general. -/

/- Lemma 51.22.4 (5). If `i = 0`, `d > 1`, and
`q ≥ q₀ + (d - 1)c`, the image of
`H⁰(X, p^*M(q)) ⟶ H⁰(X, p^*M(q - (d - 1)c))` is contained in the image of
the canonical map `I ^ (q - (d - 1)c) M ⟶
H⁰(X, p^*M(q - (d - 1)c))`.

Operator-authorized local erratum: the comparison image is that of
`I ^ (q - (d - 1)c) ⊗[A] M`, using the same canonical tensor section map
as the corrected fourth clause. All numerical bounds and hypotheses are
unchanged; no identification with the product submodule is asserted. -/

end AlgebraicGeometry.IsBlowup
