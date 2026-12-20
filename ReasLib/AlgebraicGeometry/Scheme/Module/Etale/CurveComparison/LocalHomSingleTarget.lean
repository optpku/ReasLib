/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHomComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# A degree-two target for local Hom

A sheaf of modules on the small étale site determines a cochain complex
concentrated in degree two. This gives a local Hom target whose only term
is the given sheaf, with zero differentials.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomSingleTarget
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable (B : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable (T : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

abbrev single := (HomologicalComplex.single _ (ComplexShape.up ℕ) 2).obj T

end LocalHomSingleTarget
