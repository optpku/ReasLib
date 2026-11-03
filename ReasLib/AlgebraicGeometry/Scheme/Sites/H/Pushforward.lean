/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small-étale to big h pushforward comparisons

Canonical comparison morphism of topoi `a_X = π_X ∘ ε_X` from the small étale
topos of a scheme to its big h topos, together with the Type-valued mate
identifying small étale direct images with big h direct images after `a⁻¹`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.HComparison

variable {X Y : Scheme.{u}}

variable (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology (Type (u + 1))]
variable [HasSheafify Y.smallEtaleTopology (Type (u + 1))]

end AlgebraicGeometry.Scheme.HComparison

end

end
