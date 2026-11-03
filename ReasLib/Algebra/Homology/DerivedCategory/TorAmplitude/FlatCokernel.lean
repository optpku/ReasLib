/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel.Opcycles
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat.Cokernel
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat boundary cokernels from Tor-amplitude

The canonical homological object is `E.opcycles a`.  This leaf records the module-category
specialization of the abstract opcycles criterion and exposes the source-facing differential
cokernel only through the canonical `opcyclesIsoCokernel` comparison.

@stack 0653
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.FlatCokernel

variable {R : Type u} [CommRing R]

/- Proof strategy: apply `HomologicalComplex.IsTermwiseFlat.isFlat_opcycles`, then transport the
categorical flatness predicate through `ModuleCat.isFlat_iff_module_flat`. -/

/- Proof strategy: use `hTor` to obtain exactness of the tensorized three-term segment below `a`,
then invoke `ofExactAtTensorSingle`.  The bounded-above hypothesis supplies the K-flat
representative comparison used to read derived tensor homology from `E`. -/

/- The opcycles conclusion is canonical at the homological-complex layer.  This companion keeps
the source-facing incoming-differential cokernel available without making downstream users repeat
the categorical flatness transport. -/

/- Proof strategy: apply ofTorAmplitudeGE to obtain flatness of E.opcycles a, transport
categorical flatness through E.opcyclesIsoCokernel a, and convert back with
ModuleCat.isFlat_iff_module_flat. -/

/- Proof strategy: first use `HasTorAmplitudeIn.hasTorAmplitudeGE`, then invoke
`ofTorAmplitudeGE_cokernel`; equivalently, transport the canonical opcycles conclusion across
`E.opcyclesIsoCokernel a`. -/

/- Proof strategy: extract the lower bound from `hTor` and apply `ofTorAmplitudeGE`. -/

end CategoryTheory.DerivedCategory.FlatCokernel
