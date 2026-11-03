/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for modules on ringed sites

This file separates three reusable layers: pseudofunctorial direct and inverse images for a
commutative square, the formal mate of an arbitrary inverse-image/direct-image comparison, and
the bridge from pushforward presentations of vertical inverse images to those comparisons.
Geometric criteria for producing a presentation or comparison remain in their site-specific leaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w z

namespace RingedSite.Hom

namespace CommSq

section Pullback

end Pullback

-- The displayed isomorphism is assembled entirely from the canonical composition comparisons
-- and equality transport for module pushforwards.

end CommSq

namespace BaseChange

section LowerShriek

end LowerShriek

end BaseChange

namespace PullbackPresentation

end PullbackPresentation

end RingedSite.Hom
