/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.QuotientChart
public import ReasLib.AlgebraicGeometry.Scheme.Module.InvertibleQuotient.Trivialization
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.StandardOpen

/-!
# Conormal atlases for symmetric projective bundles

The local charts remember a trivialization of the quotient line and compatible
affine coordinates over an arbitrary refinement of the test scheme.  The
fraction, local conormal morphism, and global morphism are derived from these
coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]
variable {π : P ⟶ X}

namespace ConormalChart

end ConormalChart

namespace ConormalAtlas

end ConormalAtlas

end AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation
