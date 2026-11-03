/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Relative
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.FlatModel
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative.Model
import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Model
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative models for derived internal Hom

This leaf composes the independent representative producers with the fixed Hom-complex owners.
Its primary statements target canonical `InternalHom.RHom.obj`; an optional closed-owner bridge is
available in the sibling `InternalHom.Model.RHom.Closed` leaf and is deliberately not a prerequisite
for the source-facing model producer.
The finite-Tor theorem is the basic reusable result; `IsPerfectOver.exists_internalHom_model` is
its relative-perfect refinement.  Producers return the representative comparison isomorphisms as
explicit witnesses, while the fixed-model comparison leaves remain proposition-valued.  Neither
generalized producer requires the finite-presentation hypothesis on the algebra map; the
finite-presentation specialization restores that source-facing ambient assumption when it is part
of the statement.  This source-facing producer currently follows the standard same-universe
`DerivedCategory (ModuleCat A)` presentation used by its lower representative producers; the
short `InternalHom.RHom` facade has the same boundary.  The generic enriched owner and
`InternalHom.RHom.At` remain carrier-polymorphic; a higher-universe relative producer should be
added only together with corresponding lower model owners. The model structures and their
producers retain the same canonical `RHom` availability used by the stored comparison.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CochainComplex.HomComplex

namespace CategoryTheory.DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [Module.Flat R A]
variable {K L : DerivedCategory (ModuleCat A)}

namespace InternalHom.RHom

end InternalHom.RHom

namespace InternalHom.RHom.FiniteTorModel

end InternalHom.RHom.FiniteTorModel

namespace IsPseudoCoherent

end IsPseudoCoherent

namespace InternalHom.RHom.PerfectModel

end InternalHom.RHom.PerfectModel

namespace IsPerfectOver

namespace FinitePresentation

end FinitePresentation

end IsPerfectOver

end CategoryTheory.DerivedCategory
