/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Map.Zero
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map.Preadditive

/-!
# Preadditive Maps of Projective Resolutions

This file exposes the dependent additive calculus for maps of projective resolutions through the
short, source-facing `ProjectiveResolution.Map` namespace.  The base cochain map changes under
addition, negation, and subtraction, so compatibility laws use explicit reindexing.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ProjectiveResolution.Map

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

variable {K L M : CochainComplex 𝒜 ℤ} {f g : K ⟶ L} {h k : L ⟶ M}
  {P : ProjectiveResolution K} {Q : ProjectiveResolution L}
  {R : ProjectiveResolution M}

end CochainComplex.ProjectiveResolution.Map
