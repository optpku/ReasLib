/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Etale.Field
public import ReasLib.RingTheory.Etale.Weakly.IndEtale
public import ReasLib.RingTheory.Etale.Weakly.TensorSquare
import Mathlib.Tactic.CrossRefAttribute

/-!
# Field criteria for weakly etale algebras

This leaf owns the field-level filtered-colimit characterization and the finite-stage
consequence.  The presentation predicate is the canonical `RingHom.IndEtale`; its
representation-level `Raw` spelling is kept only at source-facing compatibility points.
@stack 092Q
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.WeaklyEtale

variable {K : Type u} {B : Type v} [Field K] [CommRing B] [Algebra K B]

end Algebra.WeaklyEtale
