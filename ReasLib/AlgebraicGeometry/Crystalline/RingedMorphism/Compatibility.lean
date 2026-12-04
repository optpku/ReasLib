/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.BigRinged
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary

/-!
# Ringed crystalline and Zariski morphism imports

This module collects imports for ringed crystalline morphisms, the ringed big
Zariski site, and two-morphisms of ringed topoi. The two-morphism interface
expresses compatibility with the structure sheaves in terms of direct images.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Crystalline.Ringed

variable {p : ℕ} [Fact p.Prime]

end Scheme.Crystalline.Ringed

end AlgebraicGeometry
