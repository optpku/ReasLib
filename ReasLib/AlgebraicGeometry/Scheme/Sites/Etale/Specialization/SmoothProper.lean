/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity.LocallyConstant

/-!
# Étale specialization imports for smooth and proper morphisms

This module gathers the vanishing-cycle stalk comparison imports with the
theory of proper morphisms, and the local acyclicity imports with the theory
of smooth morphisms. It also re-exports the locally constant and torsion
coefficient constructions used in étale local acyclicity.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
