/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Open
public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward

/-!
# Crystalline imports for Mayer–Vietoris

This module collects the crystalline open and pushforward imports used
to set up Mayer–Vietoris for crystalline cohomology. The open imports
supply the ringed-site setting, while the pushforward imports bring in
evaluation, derived localization, and derived direct images of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TopologicalSpace
open RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline
