/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.LinearAlgebra.Matrix.BlockMatrices
import ReasLib.RepresentationTheory.Weil.DualPair.PairReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see ReasLib.RepresentationTheory.Weil.DualPair.KernelDecay).

This file: Finite vectors of the Weil representation are fixed by open subgroups. -/

/-- Every f in the finite part of the data space of Hom(S,T) is fixed, under the representation
`pairWeil` with characters a, b, by K × K' for some open subgroups K, K' of the two finite
adelic unitary groups. -/
lemma exists_level_pairWeil {E n n' s s'} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
    {S : Space E n s} {T : Space E n' s'} a b {f} (hf : f ∈ (S.hom T).finitePart) :
    ∃ K K' : OpenSubgroup _, ∀ᵉ (k ∈ K) (k' ∈ K'), pairWeil S T a b ((1, k), 1, k') f = f := by
  let j : _ →ₜ* G E s × G E s' := .prodMap (.inr ..) (.inr ..)
  obtain ⟨K, K', hK⟩ := NonarchimedeanGroup.prod_subset
    ((char_eventually_eq_one (.comp (.coprod (b⁻¹.1.1.comp G.det)
    (a.1.1.comp G.det)) j.1) (by simp [Function.comp_def]; fun_prop)).and
    ((G.continuous_onHom.comp j.2).snd.tendsto' _ _ (by simp) (Space.eventually_omega_eq_self hf)))
  refine ⟨K, K', ?_⟩
  simp_all [pairWeil_apply, pairChar, j, ← G.onHom_fin, Set.subset_def]
