/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Henselization.Smooth
import StacksCheckRecall

/-!
# Smoothness of henselization of ring deformation categories

For a finite-type algebra smooth outside the vanishing locus of an ideal, pair
henselization is smooth on deformation categories and identifies tangent spaces.
-/

public section

open CategoryTheory Algebra PrimeSpectrum RingPairCat

universe u

/- Lemma 93.14.3 (1): for a finite-type `k`-algebra `P` smooth on the complement
of `V(J)`, the canonical deformation functor `Def_P ⟶ Def_{P^h}` is smooth. -/

/- Lemma 93.14.3 (2): for a finite-type `k`-algebra `P` smooth on the complement
of `V(J)`, pair henselization induces a bijection on tangent spaces. -/

end
