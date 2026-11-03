/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Map.Zero
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive

/-!
# Preadditive Maps of Injective Resolutions

This file exposes the dependent additive calculus for maps of injective resolutions through the
short, source-facing `InjectiveResolution.Map` namespace.  The base cochain map changes under
addition, negation, and subtraction, so compatibility laws use explicit reindexing.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.InjectiveResolution.Map

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

variable {K L M : CochainComplex 𝒜 ℤ} {f g : K ⟶ L} {h k : L ⟶ M}
  {I : InjectiveResolution K} {J : InjectiveResolution L}
  {H : InjectiveResolution M}

end CochainComplex.InjectiveResolution.Map

