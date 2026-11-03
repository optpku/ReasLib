/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Comparison

@[expose] public section

/-!
# Lemma 34.10.10

This chapter entry is a compatibility facade for comparisons from standard
geometric cover notions to `V` covers.
-/

open CategoryTheory

universe u v

variable {T : AlgebraicGeometry.Scheme.{u}} {ι : Type v}

/- Lemma 34.10.10: any fpqc covering is a `V` covering; in particular, this
holds for fppf, syntomic, smooth, étale, and Zariski coverings, and it also
holds for ph coverings. -/

