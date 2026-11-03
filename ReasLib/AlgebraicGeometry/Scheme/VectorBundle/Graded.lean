/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cone.Basic
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.SymmetricPower

/-!
# Graded vector bundles over a scheme

A vector bundle is presented as an affine cone whose homogeneous pieces are canonically the
symmetric powers of its degree-one piece. Morphisms are the grading-preserving morphisms of the
underlying cones.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

namespace VectorBundleOver

end VectorBundleOver

namespace VectorBundleHom

end VectorBundleHom

end AlgebraicGeometry.Scheme
