/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Topology.Constructible
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open Topology
open scoped Set.Notation

universe u

/- Lemma 28.2.1: a subset of a scheme is locally constructible if and only if its trace on every
affine open subscheme is constructible. -/

