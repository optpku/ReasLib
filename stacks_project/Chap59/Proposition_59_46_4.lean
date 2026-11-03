/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ClosedImmersion
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale

@[expose] public section

universe u

/- Proposition 59.46.4: small-étale pushforward along a closed immersion is fully
faithful for sheaves of sets and abelian sheaves, with essential images characterized
by terminal restriction to the complement and support in the closed image,
respectively. Inverse image is a left inverse in both cases. -/

