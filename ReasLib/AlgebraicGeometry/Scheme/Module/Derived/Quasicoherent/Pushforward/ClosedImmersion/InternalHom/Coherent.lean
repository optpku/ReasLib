/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.FiniteCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.ClosedImmersion.InternalHom

/-!
# Coherent internal Hom for closed immersions

This module restricts bounded-below internal Hom for a closed immersion to derived objects
with coherent cohomology over a locally Noetherian target.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
