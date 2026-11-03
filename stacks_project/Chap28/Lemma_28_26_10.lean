/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionRingProj.Topology
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 28.26.10: if positive-degree homogeneous nonvanishing opens of an invertible module
cover a quasi-compact scheme, then the resulting canonical morphism to the projective spectrum
of its section ring is quasi-compact and has dense image. -/

/- The positive homogeneous cover supplies the canonical section-ring projective morphism. -/

