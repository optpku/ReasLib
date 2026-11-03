/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.UniformizerRoot
import StacksCheckRecall

/-!
# Lemma 15.115.2: adjoining a root of a uniformizer

The concrete root ring and fraction-field extension, their ramification
properties, and the intermediate-field classification are owned by
`DVR.UniformizerRoot`.

The repository path retains the legacy chapter numbering; the current Stacks entry is
Lemma 15.116.2.

@stack 09EV
-/

@[expose] public section

-- The explicit polynomial, quotient rings, and distinguished root.
@[stacks 09EV "uniformizer-root model"]
#check @DVR.UniformizerRoot.polynomial
@[stacks 09EV "uniformizer-root extension ring"]
#check @DVR.UniformizerRoot.RootRing
@[stacks 09EV "uniformizer-root fraction polynomial"]
#check @DVR.UniformizerRoot.fractionPolynomial
@[stacks 09EV "uniformizer-root field extension"]
#check @DVR.UniformizerRoot.RootExtension
@[stacks 09EV "distinguished uniformizer root"]
#check @DVR.UniformizerRoot.root

-- Lemma 15.115.2 (1), degree of the root extension.

-- Lemma 15.115.2 (2), identification of the integral closure.

-- Lemma 15.115.2 (3), the DVR property of the root ring.

-- Lemma 15.115.2 (4), the ramification index.

-- Lemma 15.115.2 (5), total ramification.

-- Lemma 15.115.2 (6a), tame ramification under the prime-to-characteristic condition.

-- Lemma 15.115.2 (6b), the intermediate-field classification.

