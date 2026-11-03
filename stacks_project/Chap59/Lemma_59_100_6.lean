/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleInverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleDerivedComparison
import StacksCheckRecall

@[expose] public section

/-!
Lemma 59.100.6 (0DDS) compares small étale and big fppf abelian sheaf cohomology via
`a_X = π_X ∘ ε_X`.  The reusable inverse-image functors and the six source clauses are owned
by `AlgebraicGeometry.Scheme.FppfEtale`; this chapter file is a labeled check facade.
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.FppfEtale
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

universe u

/- Lemma 59.100.6 (1a): ε_{X,*}(a_X⁻¹ F) ≅ π_X⁻¹ F. -/

/- Lemma 59.100.6 (1b): R^i ε_{X,*}(a_X⁻¹ F) = 0 for i > 0. -/

/- Lemma 59.100.6 (2): for finite f, a_Y⁻¹(R^i f_small,* F) ≅ R^i f_big,fppf,*(a_X⁻¹ F). -/

/- Lemma 59.100.6 (3): for K in D⁺(X_étale), π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K) is an isomorphism. -/

/- Lemma 59.100.6 (4): for finite f and K in D⁺(X_étale),
a_Y⁻¹(Rf_small,* K) ≅ Rf_big,fppf,*(a_X⁻¹ K). -/

/- Lemma 59.100.6 (5): for proper f and K in D⁺(X_étale) with torsion cohomology sheaves,
a_Y⁻¹(Rf_small,* K) ≅ Rf_big,fppf,*(a_X⁻¹ K). -/

end
