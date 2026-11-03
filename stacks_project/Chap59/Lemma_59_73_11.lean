/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Limit
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

/- Categorical filtered descent consists of descent of objects up to isomorphism,
descent of morphisms, and eventual equality of parallel morphisms. -/

/- Lemma 59.73.11 (1): Finite locally constant set-valued sheaves satisfy filtered categorical descent along
a directed inverse limit of quasi-compact, quasi-separated schemes with affine transitions. -/

/- Lemma 59.73.11 (2): Finite locally constant abelian sheaves satisfy filtered categorical descent along
a directed inverse limit of quasi-compact, quasi-separated schemes with affine transitions. -/

/- Lemma 59.73.11 (3): Locally constant sheaves of finite-type modules over a Noetherian ring satisfy filtered
categorical descent along a directed inverse limit of quasi-compact, quasi-separated schemes
with affine transitions. -/

