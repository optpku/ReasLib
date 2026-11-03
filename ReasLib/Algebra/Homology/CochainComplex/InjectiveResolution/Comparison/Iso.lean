/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison

/-!
# Canonical Homotopy Isomorphisms Between Injective Resolutions

Any two injective resolutions of the same complex are canonically isomorphic in the homotopy
category. This file packages the comparison maps into an isomorphism and records its computation,
coherence, and naturality API.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

universe v u

namespace CochainComplex.InjectiveResolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace homotopyMapIso

end homotopyMapIso

namespace homotopyMapIso

end homotopyMapIso

namespace homotopyComparisonIso

end homotopyComparisonIso

namespace homotopyComparisonIso

end homotopyComparisonIso

end CochainComplex.InjectiveResolution

