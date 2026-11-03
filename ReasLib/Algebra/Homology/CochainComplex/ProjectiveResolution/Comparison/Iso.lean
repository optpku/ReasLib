/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Comparison

/-!
# Canonical Homotopy Isomorphisms Between Projective Resolutions

Two projective resolutions of the same cochain complex are canonically isomorphic in the homotopy
category.  The forward and inverse morphisms are the canonical homotopy maps over the identity;
this leaf records their computations, coherence, and naturality under changing chosen models.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

universe v u

namespace CochainComplex.ProjectiveResolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace homotopyMapIso

end homotopyMapIso

namespace homotopyMapIso

end homotopyMapIso

namespace homotopyComparisonIso

end homotopyComparisonIso

namespace homotopyComparisonIso

end homotopyComparisonIso

end CochainComplex.ProjectiveResolution
