/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map.Zero

/-!
# Zero Maps of Projective Resolutions

This leaf specializes the variable-bound zero-map calculus to projective resolutions. It adds
only the source-facing names and comparison formula; the map data are owned by the neutral API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.ProjectiveResolution.Map

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  {K L M : CochainComplex 𝒜 ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {P : ProjectiveResolution K} {Q : ProjectiveResolution L}
  {R : ProjectiveResolution M}

end CochainComplex.ProjectiveResolution.Map
