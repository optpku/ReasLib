/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Map
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.ChosenMap
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree

/-!
# Maps and subbundles of associated vector bundles
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace AssociatedVectorBundle

variable {S : Scheme.{u}} (X : Over S)
variable {F G : X.left.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]

namespace ShortExact

variable (C : ShortComplex X.left.Modules)
variable [C.X₁.IsFiniteLocallyFree] [C.X₂.IsFiniteLocallyFree]

end ShortExact

end AssociatedVectorBundle

end AlgebraicGeometry.Scheme

