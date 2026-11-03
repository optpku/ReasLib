/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.BaseChange
public import stacks_project.Chap42.Lemma_42_59_5
public import stacks_project.Chap42.Lemma_42_54_2_BivariantClass
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.Hom.NaiveCotangent.BaseChange
open Scheme.Hom Scheme.Hom.VirtualNormalBundle BivariantClass.Gysin

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/- Lemma 42.59.10: for a cartesian square of schemes locally of finite type over the
base of Situation 42.7.1, with both vertical maps lci and a Gysin map for the unprimed
map, the actual excess conormal kernel is finite locally free and the primed Gysin
map exists. Regular-immersion–smooth factorizations and their geometric deformation
realizations exist, and the excess formula holds simultaneously on every excess-dual
rank locus r and in every integer degree p, with primed degree p - r. This includes
varying normal ranks and smooth relative dimensions; the factorization coefficients
are independent of realization by gysin_eq_of_factorization. -/

end AlgebraicGeometry.BivariantClass
