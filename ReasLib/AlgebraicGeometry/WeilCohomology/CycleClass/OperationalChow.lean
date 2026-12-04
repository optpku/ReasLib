/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass.ChernCharacter
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernCharacter
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field
public import ReasLib.AlgebraicGeometry.WeilCohomology.SmoothProjective

/-!
# Imports for operational Chow cycle classes

This module re-exports operational Chow cohomology and its restriction
interface together with rational Chow cycle classes and the Chern character
for vector-bundle `K₀`. It also exposes catenarity over fields and the smooth
projective Weil cohomology context.
-/

@[expose] public section

open Algebra.TensorProduct AlgebraicGeometry CategoryTheory
open scoped DirectSum TensorProduct

noncomputable section

universe u v w x y z q

namespace WeilCohomology

namespace OperationalChow

end OperationalChow

namespace OperationalChowCycleClass

end OperationalChowCycleClass

end WeilCohomology
