/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.StrictHenselian
public import ReasLib.RingTheory.RingHom.Local.Integral
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integral domain extensions of henselian local rings

The core API accepts an arbitrary integral ring homomorphism.  Algebra-map
specializations keep the base ring explicit because a target may carry many
algebra structures.  None of these transfers is a global instance: the source
map and base ring cannot be recovered from the target class head.

@stack 092X
-/

universe u v

namespace RingHom.IsIntegral

-- Proof strategy: present `S` as the filtered direct limit of its finite adjoin subalgebras,
-- make each finite domain stage henselian local, prove the transition maps local, and transport
-- the direct-limit henselian structure to `S`.

-- Proof strategy: install `hf.henselianLocalRing` on `S` and apply
-- `RingHom.IsIntegral.isLocalHom_of_isLocalRing`.

-- Proof strategy: obtain henselian locality from `hf.henselianLocalRing`, use
-- `hf.residueFieldMap_isPurelyInseparable hf.isLocalHom_of_henselian`, and transfer separable
-- closedness across the resulting algebraic residue-field extension.

end RingHom.IsIntegral

namespace HenselianLocalRing

-- Proof strategy: apply `RingHom.IsIntegral.henselianLocalRing` to `algebraMap R S` and
-- `Algebra.IsIntegral.isIntegral`.

-- Proof strategy: apply `RingHom.IsIntegral.isLocalHom_of_henselian` to the algebra map.

end HenselianLocalRing

namespace StrictHenselianLocalRing

-- Proof strategy: apply `RingHom.IsIntegral.strictHenselianLocalRing` to the algebra map.

end StrictHenselianLocalRing
