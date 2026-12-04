/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Evaluation
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor

/-!
# Tensor product imports for Newton polynomials

This module brings together the Newton polynomial evaluation interface for
Chern classes and tensor products of finite locally free scheme modules.
The latter import includes the fixed-rank setting, where tensoring modules
of ranks `r` and `s` gives rank `r * s`.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernPolynomial.Newton

end AlgebraicGeometry.ChernPolynomial.Newton
