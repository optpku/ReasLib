/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Directed
import StacksCheckRecall

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open TopologicalSpace

universe u v

/- Lemma 63.3.15: for a separated locally finite-type morphism and an
inclusion-directed open cover, the canonical comparison from the colimit of
restricted compact-support pushforwards to the full pushforward is an
isomorphism, naturally in the abelian étale sheaf. The transitions are the
covariance maps along open immersions. -/

