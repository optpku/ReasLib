/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.StalkLimit
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.Scheme.Module.DepthOneQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.LocalExistence
public import ReasLib.CategoryTheory.Pro.Presentation
public import ReasLib.RingTheory.Depth.Localization

/-!
# Depth-one tools for formal algebraization

The public imports gather stalk limits of formal completions, presentations of formal
module maps on affine opens, and conditions that an ideal power kill their kernels and
cokernels. They also bring in depth-one quotients, localization of depth, local dualizing
complexes, and presentations of pro-objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
