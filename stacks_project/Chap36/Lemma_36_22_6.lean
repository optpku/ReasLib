/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.InternalHom.TorIndependence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open RingedSpace.ModuleDerived RingedSite.Hom Scheme.Hom

noncomputable section

universe u

/- Lemma 36.22.6 (1): in a Tor-independent cartesian square of qcqs schemes over
`Spec B ⟶ Spec A`, derived internal-Hom base change is invertible when the source is perfect
and the target has quasicoherent cohomology. -/

/- Lemma 36.22.6 (2): in a Tor-independent cartesian square of qcqs schemes over
`Spec B ⟶ Spec A`, derived internal-Hom base change is invertible for a pseudo-coherent source
and a bounded-below target with quasicoherent cohomology when `B` has finite Tor dimension over
`A`. -/

