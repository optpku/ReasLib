/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail.Terminal
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.RationalTail
open AlgebraicGeometry.SchemeOverField.RationalTail.ContractionChain
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

noncomputable section

universe u

/- Lemma 53.23.6 (1): a terminating rational-tail contraction chain in genus zero has
endpoint an irreducible plane conic. -/

/- Lemma 53.23.6 (2): a terminating rational-tail contraction chain in genus one has
trivial dualizing module on its endpoint. -/

/- Lemma 53.23.6 (3): in genus at least two, every integral tensor power of the endpoint
dualizing module of exponent at least two is globally generated. -/

/- Lemma 53.23.6 (4): in positive genus, any two terminal rational-tail contraction chains
have uniquely compatibly isomorphic endpoints. -/

/- Lemma 53.23.6 (5): after a field extension, the base-changed contraction morphism is
represented by a concrete rational-tail contraction chain. -/

/- Lemma 53.23.6 (6): rational tails do not reappear on the endpoint after extending the
ground field. -/

/- Lemma 53.23.6 (7): every terminal base-changed contraction chain has a unique endpoint
isomorphism compatible with the base-changed original contraction morphism. -/

