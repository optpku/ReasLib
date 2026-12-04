/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.RegularImmersion
public import ReasLib.AlgebraicGeometry.ChowGroup.Total
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Closed
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Total Chow groups in Gysin theory over a field

This module re-exports total relative Chow groups, which assemble the Chow
groups in all integer degrees, together with the Gysin interfaces for regular
immersions. The imports also give the scheme-over-a-field setting and the
universal catenarity of fields and their spectra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

variable {k : Type u} [Field k]

end AlgebraicGeometry.BivariantClass
