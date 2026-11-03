/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Zero

/-!
# Zero Maps of Injective Resolutions

This leaf specializes the variable-bound zero-map calculus to injective resolutions. It adds
only the source-facing names and comparison formula; the map data are owned by the neutral API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.InjectiveResolution.Map

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  {K L M : CochainComplex 𝒜 ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {I : InjectiveResolution K} {J : InjectiveResolution L}
  {H : InjectiveResolution M}

end CochainComplex.InjectiveResolution.Map

