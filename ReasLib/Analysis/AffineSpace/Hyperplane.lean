/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module
public import ReasLib.Analysis.AffineSpace.Basic
import ReasLib.Analysis.AffineSpace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplanes in real coordinate space

In positive dimension, the hyperplanes in `ℝ^n` are exactly the sets defined by a
single dot-product equation with a nonzero normal vector. The normal and offset
are unique up to multiplication by the same nonzero scalar.

The module relates constant dot products on a nonempty set to the orthogonal
complement of the direction of its affine span. It also shows that every proper
affine span lies in a hyperplane and that every affine subset of `ℝ^n` with
`0 < n` is an intersection of finitely many hyperplanes.
-/

public section

/-- An `(n - 1)`-dimensional affine set in `Real^n` is called a hyperplane. -/
@[expose] def IsHyperplane (n : Nat) (M : Set (Fin n → Real)) : Prop :=
  ∃ hM : IsAffineSet n M, affineSetDim n M hM = Int.ofNat (n - 1)

/-- The submodule of vectors orthogonal to every element of a given submodule. -/
@[expose] def orthogonalComplement (n : Nat) (L : Submodule Real (Fin n -> Real)) :
    Submodule Real (Fin n -> Real) where
  carrier := {x | ∀ y ∈ L, x ⬝ᵥ y = 0}
  zero_mem' := by
    intro y hy
    simp
  add_mem' := by
    intro x y hx hy z hz
    simp [hx z hz, hy z hz]
  smul_mem' := by
    intro c x hx z hz
    simp [hx z hz]

/-- The linear functional `x ↦ x ⬝ᵥ b`. -/
@[expose] def dotProductLinear (n : Nat) (b : Fin n → Real) : Module.Dual Real (Fin n → Real) :=
  { toFun := fun x => x ⬝ᵥ b
    map_add' := by
      intro x y
      simp
    map_smul' := by
      intro c x
      simp }

/-- The kernel of `dotProductLinear` is the zero dot-product set. -/
lemma LinearMap.coe_ker_dotProductLinear (n : Nat) (b : Fin n → Real) :
    ((LinearMap.ker (dotProductLinear n b)) : Set (Fin n → Real)) = {x | x ⬝ᵥ b = 0} := by
  ext x
  simp [dotProductLinear]

/-- A nonzero vector gives a nonzero dot-product functional. -/
lemma dotProductLinear_ne_zero (n : Nat) {b : Fin n → Real} (hb : b ≠ 0) :
    dotProductLinear n b ≠ 0 := by
  have hlinear (v : Fin n → Real) :
      dotProductEquiv Real (Fin n) v = dotProductLinear n v := by
    apply LinearMap.ext
    intro x
    exact dotProduct_comm v x
  intro hzero
  apply hb
  apply (dotProductEquiv Real (Fin n)).injective
  rw [hlinear, hzero, map_zero]

/-- Any nonzero linear functional on `Fin n → ℝ` is a dot-product functional. -/
lemma dual_eq_dotProductLinear (n : Nat) (f : Module.Dual Real (Fin n → Real)) (hf : f ≠ 0) :
    ∃ b : Fin n → Real, b ≠ 0 ∧ f = dotProductLinear n b := by
  obtain ⟨b, hb⟩ := (dotProductEquiv Real (Fin n)).surjective f
  have heq : f = dotProductLinear n b := by
    rw [← hb]
    apply LinearMap.ext
    intro x
    exact dotProduct_comm b x
  refine ⟨b, ?_, heq⟩
  intro hb0
  apply hf
  rw [← hb, hb0, map_zero]

/-- A dot-product level set is affine. -/
lemma dotProduct_levelset_isAffine (n : Nat) (β : Real) (b : Fin n → Real) :
    IsAffineSet n {x : Fin n → Real | x ⬝ᵥ b = β} := by
  intro x y hx hy r
  have hx' : x ⬝ᵥ b = β := hx
  have hy' : y ⬝ᵥ b = β := hy
  have hcalc :
      ((1 - r) • x + r • y) ⬝ᵥ b = (1 - r) • β + r • β := by
    calc
      ((1 - r) • x + r • y) ⬝ᵥ b
          = ((1 - r) • x) ⬝ᵥ b + (r • y) ⬝ᵥ b := by
              simp
      _ = (1 - r) • (x ⬝ᵥ b) + r • (y ⬝ᵥ b) := by
            simp [smul_dotProduct]
      _ = (1 - r) • β + r • β := by simp [hx', hy']
  have hβ : (1 - r) • β + r • β = β := by
    -- scalar algebra in `Real`
    have hβ' : (1 - r) * β + r * β = β := by ring
    simpa [smul_eq_mul] using hβ'
  calc
    ((1 - r) • x + r • y) ⬝ᵥ b = (1 - r) • β + r • β := hcalc
    _ = β := hβ

/-- A nonzero normal gives a point on the level set and a translation by the kernel. -/
lemma exists_dotProduct_eq_and_levelset_eq_translate (n : Nat) (β : Real) (b : Fin n → Real) (hb : b ≠ 0) :
    ∃ x0 : Fin n → Real,
      x0 ⬝ᵥ b = β ∧
        {x : Fin n → Real | x ⬝ᵥ b = β} =
          SetTranslate n {x : Fin n → Real | x ⬝ᵥ b = 0} x0 := by
  obtain ⟨x₀, hx₀⟩ :=
    (LinearMap.surjective_iff_ne_zero.mpr (dotProductLinear_ne_zero n hb)) β
  change x₀ ⬝ᵥ b = β at hx₀
  refine ⟨x₀, hx₀, ?_⟩
  let e := (LinearEquiv.funUnique (Fin 1) Real Real).symm
  have h := translate_eq_linear_fiber (LinearMap.ker (dotProductLinear n b))
    x₀ (e.toLinearMap.comp (dotProductLinear n b)) (e.ker_comp _)
  rw [LinearMap.coe_ker_dotProductLinear] at h
  rw [h]
  ext x
  change x ⬝ᵥ b = β ↔ e (x ⬝ᵥ b) = e (x₀ ⬝ᵥ b)
  rw [e.injective.eq_iff, hx₀]

/-- The kernel of a nonzero dot-product functional has dimension `n - 1`. -/
lemma finrank_ker_dotProductLinear (n : Nat) (b : Fin n → Real) (hb : b ≠ 0) :
    Module.finrank Real (LinearMap.ker (dotProductLinear n b)) = n - 1 := by
  have hf : dotProductLinear n b ≠ 0 := dotProductLinear_ne_zero (n:=n) hb
  have h :=
    (Module.Dual.finrank_ker_add_one_of_ne_zero (f:=dotProductLinear n b) hf)
  have h' : Module.finrank Real (LinearMap.ker (dotProductLinear n b)) + 1 = n := by
    simpa [Module.finrank_fin_fun (R:=Real) (n:=n)] using h
  have hnpos : 0 < n := by
    by_contra hn
    have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hzero
    have : b = 0 := by
      funext i
      exact (Fin.elim0 i)
    exact hb this
  have h1 : 1 ≤ n := by omega
  have h'' :
      Module.finrank Real (LinearMap.ker (dotProductLinear n b)) + 1 = (n - 1) + 1 := by
    calc
      Module.finrank Real (LinearMap.ker (dotProductLinear n b)) + 1 = n := h'
      _ = (n - 1) + 1 := by
        exact (Nat.sub_add_cancel h1).symm
  exact Nat.add_right_cancel h''

/-- Codimension-one submodules are dot-product kernels. -/
lemma Submodule.exists_eq_dotProduct_zero_of_codim_one (n : Nat) (L : Submodule Real (Fin n → Real))
    (hL : Module.finrank Real L = n - 1) (hn : 0 < n) :
    ∃ b : Fin n → Real, b ≠ (0 : Fin n → Real) ∧
      (L : Set (Fin n → Real)) = {x : Fin n → Real | x ⬝ᵥ b = 0} := by
  have hlt : n - 1 < n := by
    cases n with
    | zero =>
        cases (Nat.lt_irrefl 0 hn)
    | succ n =>
        simp
  have htop_fin :
      Module.finrank Real (⊤ : Submodule Real (Fin n → Real)) = n := by
    simp [Module.finrank_fin_fun (R:=Real) (n:=n)]
  have hneq : L ≠ ⊤ := by
    intro htop
    have hL' :
        Module.finrank Real (⊤ : Submodule Real (Fin n → Real)) = n - 1 := by
      rw [← htop]
      exact hL
    have h' : n = n - 1 := by
      calc
        n = Module.finrank Real (⊤ : Submodule Real (Fin n → Real)) := by
          symm
          exact htop_fin
        _ = n - 1 := hL'
    exact (ne_of_lt hlt) h'.symm
  have hltop : L < ⊤ := lt_of_le_of_ne le_top hneq
  rcases Submodule.exists_le_ker_of_lt_top L hltop with ⟨f, hf, hle⟩
  rcases dual_eq_dotProductLinear n f hf with ⟨b, hb, hf_eq⟩
  have hker_fin : Module.finrank Real (LinearMap.ker f) = n - 1 := by
    have h :=
      (Module.Dual.finrank_ker_add_one_of_ne_zero (f:=f) hf)
    have h' : Module.finrank Real (LinearMap.ker f) + 1 = n := by
      simpa [Module.finrank_fin_fun (R:=Real) (n:=n)] using h
    have h1 : 1 ≤ n := hn
    have h'' :
        Module.finrank Real (LinearMap.ker f) + 1 = (n - 1) + 1 := by
      calc
        Module.finrank Real (LinearMap.ker f) + 1 = n := h'
        _ = (n - 1) + 1 := by exact (Nat.sub_add_cancel h1).symm
    exact Nat.add_right_cancel h''
  have hker_eq : L = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    calc
      Module.finrank Real L = n - 1 := hL
      _ = Module.finrank Real (LinearMap.ker f) := by symm; exact hker_fin
  have hker_set :
      (LinearMap.ker f : Set (Fin n → Real)) = {x : Fin n → Real | x ⬝ᵥ b = 0} := by
    simpa [hf_eq] using (LinearMap.coe_ker_dotProductLinear n b)
  have hL_set :
      (L : Set (Fin n → Real)) = {x : Fin n → Real | x ⬝ᵥ b = 0} := by
    simpa [hker_eq] using hker_set
  exact ⟨b, hb, hL_set⟩

/-- Equality of dot-product level sets gives equality of the zero-level kernels. -/
lemma dotProduct_zero_level_eq_of_levelset_eq (n : Nat) (b b' : Fin n → Real) (β β' : Real) (x0 : Fin n → Real)
    (hx0 : x0 ⬝ᵥ b = β)
    (hH : {x : Fin n → Real | x ⬝ᵥ b = β} = {x : Fin n → Real | x ⬝ᵥ b' = β'}) :
    {x : Fin n → Real | x ⬝ᵥ b = 0} = {x : Fin n → Real | x ⬝ᵥ b' = 0} := by
  have hx0' : x0 ⬝ᵥ b' = β' := by
    have hx0mem : x0 ∈ {x : Fin n → Real | x ⬝ᵥ b = β} := by
      simp [hx0]
    have hx0mem' : x0 ∈ {x : Fin n → Real | x ⬝ᵥ b' = β'} := by
      simpa [hH] using hx0mem
    simpa using hx0mem'
  ext x
  constructor
  · intro hx
    have hx' : x ⬝ᵥ b = 0 := by
      simpa using hx
    have hsum_mem : x + x0 ∈ {x : Fin n → Real | x ⬝ᵥ b = β} := by
      have : (x + x0) ⬝ᵥ b = β := by
        calc
          (x + x0) ⬝ᵥ b = x ⬝ᵥ b + x0 ⬝ᵥ b := by
            simp
          _ = 0 + β := by simp [hx', hx0]
          _ = β := by simp
      simp [this]
    have hsum_mem' : x + x0 ∈ {x : Fin n → Real | x ⬝ᵥ b' = β'} := by
      simpa [hH] using hsum_mem
    have hsum' : (x + x0) ⬝ᵥ b' = β' := by
      simpa using hsum_mem'
    have hcalc : (x + x0) ⬝ᵥ b' = x ⬝ᵥ b' + x0 ⬝ᵥ b' := by
      simp
    have : x ⬝ᵥ b' = 0 := by
      linarith [hsum', hcalc, hx0']
    simpa using this
  · intro hx
    have hx' : x ⬝ᵥ b' = 0 := by
      simpa using hx
    have hsum_mem : x + x0 ∈ {x : Fin n → Real | x ⬝ᵥ b' = β'} := by
      have : (x + x0) ⬝ᵥ b' = β' := by
        calc
          (x + x0) ⬝ᵥ b' = x ⬝ᵥ b' + x0 ⬝ᵥ b' := by
            simp
          _ = 0 + β' := by simp [hx', hx0']
          _ = β' := by simp
      simp [this]
    have hsum_mem' : x + x0 ∈ {x : Fin n → Real | x ⬝ᵥ b = β} := by
      simpa [hH.symm] using hsum_mem
    have hsum' : (x + x0) ⬝ᵥ b = β := by
      simpa using hsum_mem'
    have hcalc : (x + x0) ⬝ᵥ b = x ⬝ᵥ b + x0 ⬝ᵥ b := by
      simp
    have : x ⬝ᵥ b = 0 := by
      linarith [hsum', hcalc, hx0]
    simpa using this

/-- Nonzero linear functionals with the same kernel are scalar multiples. -/
lemma Module.Dual.exists_ne_zero_smul_of_ker_eq (n : Nat)
    (f g : Module.Dual Real (Fin n → Real)) (hf : f ≠ 0) (hg : g ≠ 0)
    (hker : LinearMap.ker f = LinearMap.ker g) :
    ∃ c : Real, c ≠ 0 ∧ g = c • f := by
  classical
  have hx0 : ∃ x0 : Fin n → Real, f x0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply LinearMap.ext
    intro x
    exact h x
  rcases hx0 with ⟨x0, hx0⟩
  let c : Real := g x0 / f x0
  have hcf : g = c • f := by
    apply LinearMap.ext
    intro x
    have hxker : x - (f x / f x0) • x0 ∈ LinearMap.ker f := by
      change f (x - (f x / f x0) • x0) = 0
      have hmul : (f x / f x0) * f x0 = f x := by
        field_simp [hx0]
      simp [smul_eq_mul, hmul]
    have hxker' : x - (f x / f x0) • x0 ∈ LinearMap.ker g := by
      simpa [hker] using hxker
    have hxg : g (x - (f x / f x0) • x0) = 0 := by
      simpa using hxker'
    have hxg' : g x - (f x / f x0) * g x0 = 0 := by
      simpa [smul_eq_mul] using hxg
    have hxg'' : g x = (f x / f x0) * g x0 := by
      linarith
    have hmul' : (f x / f x0) * g x0 = (g x0 / f x0) * f x := by
      field_simp [hx0]
    have hxg''' : g x = c * f x := by
      calc
        g x = (f x / f x0) * g x0 := hxg''
        _ = (g x0 / f x0) * f x := hmul'
        _ = c * f x := by simp [c]
    simp [LinearMap.smul_apply, smul_eq_mul, hxg''']
  have hc : c ≠ 0 := by
    intro hc
    apply hg
    have hzero : g = 0 := by
      calc
        g = c • f := hcf
        _ = 0 := by simp [hc]
    exact hzero
  exact ⟨c, hc, hcf⟩

/-- Two presentations of the same hyperplane with nonzero normals differ by a common
nonzero scalar multiplying both the normal and the offset. -/
lemma exists_ne_zero_smul_of_dotProduct_levelset_eq (n : Nat) (b b' : Fin n → Real) (β β' : Real)
    (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hH : {x : Fin n → Real | x ⬝ᵥ b = β} = {x : Fin n → Real | x ⬝ᵥ b' = β'}) :
    ∃ c : Real, c ≠ 0 ∧ b' = c • b ∧ β' = c * β := by
  classical
  rcases exists_dotProduct_eq_and_levelset_eq_translate n β b hb with ⟨x0, hx0, -⟩
  have hx0' : x0 ⬝ᵥ b' = β' := by
    have hx0mem : x0 ∈ {x : Fin n → Real | x ⬝ᵥ b = β} := by
      simp [hx0]
    have hx0mem' : x0 ∈ {x : Fin n → Real | x ⬝ᵥ b' = β'} := by
      simpa [hH] using hx0mem
    simpa using hx0mem'
  have hker_set :
      {x : Fin n → Real | x ⬝ᵥ b = 0} = {x : Fin n → Real | x ⬝ᵥ b' = 0} :=
    dotProduct_zero_level_eq_of_levelset_eq n b b' β β' x0 hx0 hH
  have hker :
      LinearMap.ker (dotProductLinear n b) =
        LinearMap.ker (dotProductLinear n b') := by
    ext x
    have hx :
        x ∈ {x : Fin n → Real | x ⬝ᵥ b = 0} ↔
          x ∈ {x : Fin n → Real | x ⬝ᵥ b' = 0} := by
      have := congrArg (fun s => x ∈ s) hker_set
      simpa using this
    simpa [dotProductLinear, LinearMap.coe_ker_dotProductLinear] using hx
  have hf : dotProductLinear n b ≠ 0 := dotProductLinear_ne_zero (n:=n) hb
  have hg : dotProductLinear n b' ≠ 0 := dotProductLinear_ne_zero (n:=n) hb'
  rcases
      Module.Dual.exists_ne_zero_smul_of_ker_eq n (dotProductLinear n b)
        (dotProductLinear n b') hf hg hker with ⟨c, hc, hsmul⟩
  have hb' : b' = c • b := by
    funext i
    have h := congrArg (fun f => f (Pi.single i 1)) hsmul
    simpa [dotProductLinear, smul_eq_mul, single_dotProduct] using h
  have hβ' : β' = c * β := by
    have h := congrArg (fun f => f x0) hsmul
    simpa [dotProductLinear, smul_eq_mul, hx0, hx0'] using h
  exact ⟨c, hc, hb', hβ'⟩

/-- Given `β : Real` and non-zero `b : Real^n`, the set
`{x | ⟪x, b⟫ = β}` is a hyperplane in `Real^n`. Moreover, every hyperplane admits such
a representation, with `b` and `β` unique up to a common non-zero multiple. -/
theorem hyperplane_iff_eq_dotProduct (n : Nat) (hn : 0 < n) :
    (∀ (β : Real) (b : Fin n → Real), b ≠ 0 →
      IsHyperplane n {x : Fin n → Real | x ⬝ᵥ b = β}) ∧
    (∀ H : Set (Fin n → Real), IsHyperplane n H →
      ∃ b : Fin n → Real, ∃ β : Real,
        b ≠ 0 ∧ H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
          ∀ b' : Fin n → Real, ∀ β' : Real, b' ≠ 0 →
            H = {x : Fin n → Real | x ⬝ᵥ b' = β'} →
              ∃ c : Real, c ≠ 0 ∧ b' = c • b ∧ β' = c * β) := by
  classical
  constructor
  · intro β b hb
    let M : Set (Fin n → Real) := {x : Fin n → Real | x ⬝ᵥ b = β}
    have hM : IsAffineSet n M := dotProduct_levelset_isAffine n β b
    rcases exists_dotProduct_eq_and_levelset_eq_translate n β b hb with ⟨x0, hx0, htrans⟩
    have hne : Set.Nonempty M := ⟨x0, by simp [M, hx0]⟩
    have hparallel :
        IsParallelAffineSet n M ((LinearMap.ker (dotProductLinear n b)) : Set (Fin n → Real)) := by
      refine ⟨x0, ?_⟩
      simpa [M, LinearMap.coe_ker_dotProductLinear] using htrans
    have hdim : affineSetDim n M hM = Int.ofNat (n - 1) := by
      rw [affineSetDim_eq_finrank_of_parallel n M hM hne _ hparallel,
        finrank_ker_dotProductLinear n b hb]
    exact ⟨hM, hdim⟩
  · intro H hH
    rcases hH with ⟨hHaff, hHdim⟩
    have hne : Set.Nonempty H := by
      by_contra hne
      have hempty := affineSetDim_eq_neg_one_of_empty n H hHaff hne
      rw [hHdim] at hempty
      exact Int.noConfusion hempty
    obtain ⟨L0, ⟨hL0, _⟩, _⟩ := parallel_submodule_unique_of_affine n H hHaff hne
    have hL0dim : Module.finrank Real L0 = n - 1 :=
      Int.ofNat.inj ((affineSetDim_eq_finrank_of_parallel n H hHaff hne L0 hL0).symm.trans hHdim)
    rcases hL0 with ⟨x0, hx0⟩
    rcases Submodule.exists_eq_dotProduct_zero_of_codim_one n L0 hL0dim hn with ⟨b, hb, hL0ker⟩
    let β : Real := x0 ⬝ᵥ b
    have hH_eq : H = {x : Fin n → Real | x ⬝ᵥ b = β} := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ SetTranslate n (L0 : Set (Fin n → Real)) x0 := by
          simpa [hx0] using hx
        rw [mem_SetTranslate_iff] at hx'
        rcases hx' with ⟨y, hy, rfl⟩
        have hy' : y ⬝ᵥ b = 0 := by
          have : y ∈ (L0 : Set (Fin n → Real)) := hy
          simpa [hL0ker] using this
        calc
        (y + x0) ⬝ᵥ b = y ⬝ᵥ b + x0 ⬝ᵥ b := by
            simp
          _ = 0 + β := by simp [hy', β]
          _ = β := by simp
      · intro hx
        have hx' : x ⬝ᵥ b = β := by
          simpa using hx
        have hx' : (x - x0) ⬝ᵥ b = 0 := by
          calc
          (x - x0) ⬝ᵥ b = x ⬝ᵥ b - x0 ⬝ᵥ b := by
              simp
            _ = β - β := by simp [hx', β]
            _ = 0 := by ring
        have hxL : x - x0 ∈ (L0 : Set (Fin n → Real)) := by
          simpa [hL0ker] using hx'
        have : x ∈ SetTranslate n (L0 : Set (Fin n → Real)) x0 := by
          rw [mem_SetTranslate_iff]
          exact ⟨x - x0, hxL, by simp⟩
        simpa [hx0] using this
    refine ⟨b, β, hb, hH_eq, ?_⟩
    intro b' β' hb' hH'
    have hH'' : {x : Fin n → Real | x ⬝ᵥ b = β} =
        {x : Fin n → Real | x ⬝ᵥ b' = β'} := by
      simpa [hH_eq] using hH'
    simpa [hH_eq] using
      (exists_ne_zero_smul_of_dotProduct_levelset_eq n b b' β β' hb hb' hH'')

/-- A nonzero vector `b` is normal to `H` if `H` is a level set of `x ↦ x ⬝ᵥ b`. -/
@[expose] def ReasLib.IsHyperplaneNormal (n : Nat) (H : Set (Fin n → Real)) (b : Fin n → Real) : Prop :=
  ∃ β : Real, b ≠ 0 ∧ H = {x : Fin n → Real | x ⬝ᵥ b = β}

namespace ReasLib

/-- A nonzero normal vector gives a hyperplane as a row equation set. -/
lemma dotProduct_fiber_isHyperplane (n : Nat) (b : Fin n → Real) (β : Real) (hb : b ≠ 0) :
    IsHyperplane n {x : Fin n → Real | x ⬝ᵥ b = β} := by
  have hn : 0 < n := by
    by_contra h
    have hzero : n = 0 := Nat.eq_zero_of_not_pos h
    subst hzero
    apply hb
    funext i
    exact (Fin.elim0 i)
  exact (hyperplane_iff_eq_dotProduct n hn).1 β b hb

/-- The empty set is a finite intersection of two parallel hyperplanes when `n > 0`. -/
lemma empty_eq_sInter_hyperplanes (n : Nat) (hn : 0 < n) :
    ∃ S : Finset (Set (Fin n → Real)),
      (∀ H ∈ S, IsHyperplane n H) ∧
        (⋂₀ (S : Set (Set (Fin n → Real))) = (∅ : Set (Fin n → Real))) := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let b : Fin n → Real := Pi.single i0 (1 : Real)
  have hb : b ≠ 0 := by
    intro hzero
    have : (1 : Real) = 0 := by
      simpa [b] using congrArg (fun f => f i0) hzero
    exact one_ne_zero this
  let H0 : Set (Fin n → Real) := {x : Fin n → Real | x ⬝ᵥ b = 0}
  let H1 : Set (Fin n → Real) := {x : Fin n → Real | x ⬝ᵥ b = 1}
  let S : Finset (Set (Fin n → Real)) := {H0, H1}
  refine ⟨S, ?_, ?_⟩
  · intro H hH
    have hH' : H = H0 ∨ H = H1 := by
      simpa [S] using hH
    rcases hH' with rfl | rfl
    · exact dotProduct_fiber_isHyperplane n b 0 hb
    · exact dotProduct_fiber_isHyperplane n b 1 hb
  · ext x
    constructor
    · intro hx
      have hx0 : x ⬝ᵥ b = 0 := by
        have hx0' : x ∈ H0 := (Set.mem_sInter).1 hx _ (by simp [S])
        simpa [H0] using hx0'
      have hx1 : x ⬝ᵥ b = 1 := by
        have hx1' : x ∈ H1 := (Set.mem_sInter).1 hx _ (by simp [S])
        simpa [H1] using hx1'
      have hx1' := hx1
      simp [hx0] at hx1'
    · intro hx
      exact hx.elim

/-- Every affine subset of `ℝⁿ` with `0 < n` is the intersection of a finite family
of hyperplanes. -/
theorem IsAffineSet.exists_finset_hyperplanes (n : Nat) (M : Set (Fin n → Real)) (hn : 0 < n) :
    IsAffineSet n M →
      ∃ S : Finset (Set (Fin n → Real)),
        (∀ H ∈ S, IsHyperplane n H) ∧ M = ⋂₀ (S : Set (Set (Fin n → Real))) := by
  classical
  intro hM
  have hrepr := (affineSet_iff_eq_mulVec (m:=0) (n:=n) (b:=0) (B:=0)).2
  rcases hrepr M hM with ⟨m, b, B, hMrepr⟩
  let rowSet : Fin m → Set (Fin n → Real) :=
    fun i => {x : Fin n → Real | (B i) ⬝ᵥ x = b i}
  by_cases hbad : ∃ i : Fin m, B i = 0 ∧ b i ≠ 0
  · have hMempty : M = (∅ : Set (Fin n → Real)) := by
      ext x
      constructor
      · intro hx
        rcases hbad with ⟨i, hBi, hbi⟩
        have hx' : B.mulVec x = b := by
          simpa [hMrepr] using hx
        have hx_i : (B i) ⬝ᵥ x = b i := by
          have h := congrArg (fun f => f i) hx'
          simpa [Matrix.mulVec] using h
        have : (0 : Real) = b i := by
          simpa [hBi, dotProduct_comm, dotProduct_zero] using hx_i
        exact (hbi this.symm).elim
      · intro hx
        exact hx.elim
    rcases empty_eq_sInter_hyperplanes n hn with ⟨S, hS, hSempty⟩
    refine ⟨S, hS, ?_⟩
    simp [hMempty, hSempty]
  · have hzero : ∀ i : Fin m, B i = 0 → b i = 0 := by
      intro i hBi
      by_contra hbi
      exact hbad ⟨i, hBi, hbi⟩
    let Sidx : Finset (Fin m) := Finset.univ.filter (fun i => B i ≠ 0)
    let S : Finset (Set (Fin n → Real)) := Sidx.image rowSet
    have hS : ∀ H ∈ S, IsHyperplane n H := by
      intro H hH
      rcases Finset.mem_image.1 hH with ⟨i, hi, rfl⟩
      have hi' : B i ≠ 0 := by
        have hi' := hi
        dsimp [Sidx] at hi'
        exact (Finset.mem_filter.1 hi').2
      have hH' : IsHyperplane n {x : Fin n → Real | x ⬝ᵥ (B i) = b i} :=
        dotProduct_fiber_isHyperplane n (B i) (b i) hi'
      simpa [rowSet, dotProduct_comm] using hH'
    have hM_sInter_full :
        M = ⋂₀ ((Finset.univ.image rowSet) : Set (Set (Fin n → Real))) := by
      have h := (mulVec_fiber_eq_sInter_rows (m:=m) (n:=n) (B:=B) (b:=b))
      simpa [rowSet, hMrepr] using h
    have hInter_eq :
        ⋂₀ ((Finset.univ.image rowSet) : Set (Set (Fin n → Real))) =
          ⋂₀ (S : Set (Set (Fin n → Real))) := by
      ext x
      constructor
      · intro hx
        refine (Set.mem_sInter).2 ?_
        intro H hH
        have hH' : H ∈ S := hH
        rcases Finset.mem_image.1 hH' with ⟨i, hi, rfl⟩
        have hmem : rowSet i ∈ (Finset.univ.image rowSet) := by
          refine Finset.mem_image.2 ?_
          exact ⟨i, Finset.mem_univ i, rfl⟩
        have hx' : x ∈ rowSet i := (Set.mem_sInter).1 hx _ hmem
        simpa [rowSet] using hx'
      · intro hx
        refine (Set.mem_sInter).2 ?_
        intro H hH
        have hH' : H ∈ (Finset.univ.image rowSet) := hH
        rcases Finset.mem_image.1 hH' with ⟨i, _, rfl⟩
        by_cases hBi : B i = 0
        · have hbi0 : b i = 0 := hzero i hBi
          have hx' : (B i) ⬝ᵥ x = b i := by
            simp [hBi, hbi0, dotProduct_comm, dotProduct_zero]
          simpa [rowSet] using hx'
        · have hi' : i ∈ Sidx := by
            have hi' : i ∈ Finset.univ.filter (fun i => B i ≠ 0) := by
              exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hBi⟩
            simpa [Sidx] using hi'
          have hmem : rowSet i ∈ S := by
            refine Finset.mem_image.2 ?_
            exact ⟨i, hi', rfl⟩
          have hx' : x ∈ rowSet i := (Set.mem_sInter).1 hx _ hmem
          simpa [rowSet] using hx'
    refine ⟨S, hS, ?_⟩
    exact hM_sInter_full.trans hInter_eq

end ReasLib

end
