/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport

/-!
# Existence of scheme-theoretic supports of finite-type quasi-coherent modules

A finite-type quasi-coherent module on an algebraic space is the pushforward of
a quasi-coherent module from a smallest closed subspace. Étale inverse image
recovers the scheme-theoretic support on a scheme.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 67.15.3 (1): Let `S` be a scheme. Let `X` be an algebraic space over `S`.
Let `F` be a finite type quasi-coherent `𝒪_X`-module. There exists a smallest
closed subspace `i : Z ⟶ X` such that there exists a quasi-coherent `𝒪_Z`-module
`G` with `(pushforward i).obj G ≅ F`. -/

/- There exists a least closed subspace of `X` through which `F` is a
quasi-coherent pushforward. -/

/- Lemma 67.15.3 (2): If `U` is a scheme and `φ : ofOver U ⟶ X` is an étale
morphism, then `Z ×_X U` is a scheme-theoretic support of `φ* F`. -/

/- Under an étale morphism from a scheme, the inverse image of a
scheme-theoretic support of `F` is uniquely isomorphic over `ofOver U` to the
algebraic space of the scheme-theoretic support of the restriction of `φ* F`. -/

/- Lemma 67.15.3 (3): The quasi-coherent sheaf `G` is unique up to unique
isomorphism. -/

/- Lemma 67.15.3 (4): The quasi-coherent sheaf `G` is of finite type. -/

/- Lemma 67.15.3 (5): The support of `F` is `|Z|`. -/

/- The support of a quasi-coherent descent `G` of `F` along a scheme-theoretic
support is all of `|Z|`. -/

