/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Injective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Injective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.Scheme.Etale.SmallToBig.Module
open ComplexShape

noncomputable section

universe u

/- Lemma 84.5.2 (1): inverse image from `(Spaces/X)_étale` to `Y_étale` along an
arbitrary morphism of algebraic spaces over `S` preserves injective abelian sheaves. -/

/- Lemma 84.5.2 (2): restriction from `(Spaces/X)_étale` to `X_étale` preserves
injective abelian sheaves. -/

/- Lemma 84.5.2 (3): inverse image from `(Spaces/X)_étale` to `Y_étale` along an
arbitrary morphism of algebraic spaces over `S` preserves K-injective cochain
complexes of abelian sheaves. -/

/- Lemma 84.5.2 (4): restriction from `(Spaces/X)_étale` to `X_étale` preserves
K-injective cochain complexes of abelian sheaves. -/

/- Lemma 84.5.2 (5): the corresponding statements for modules do not hold. -/

end
