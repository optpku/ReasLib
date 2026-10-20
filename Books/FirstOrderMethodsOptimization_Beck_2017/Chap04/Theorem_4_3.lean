import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Data.EReal.Supremum
import ReasLib.Analysis.Convex.Conjugate
import ReasLib.LinearAlgebra.Matrix.Dual

open Matrix
open scoped BigOperators

universe u

/-- Helper for Theorem 4.3: a finite sum of `EReal` terms stays away from `⊥` if each summand
stays away from `⊥`. -/
lemma finset_ereal_sum_ne_bot {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    s.sum φ ≠ ⊥ := by
  -- Reduce `∑ i in s, φ i = ⊥` to the impossible claim that one summand equals `⊥`.
  intro hsum
  rcases WithBot.sum_eq_bot_iff.mp hsum with ⟨i, hi, hbot⟩
  exact hφ i hi hbot

#check (EReal.iSup_add_eq_iSup_prod : ∀ {α β : Type*} (u : α → EReal) (v : β → EReal),
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2)

#check (fin_succ_affine_term_eq_head_add_tail :
    ∀ {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) (x : ∀ i, E i),
    (((LinearMap.lsum ℝ E ℝ y) x : ℝ) : EReal) - ∑ i, f i (x i) =
      ((y 0 (x 0) : EReal) - f 0 (x 0)) +
        ((((LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ))
            (fun i ↦ x i.succ) : ℝ) : EReal) -
          ∑ i : Fin n, f i.succ (x i.succ)))

#check (conjugate_function_separable_sum_finSucc :
    ∀ {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)),
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      conjugate_function (f 0) (y 0) +
        conjugate_function
          (fun x : ∀ i : Fin n, E i.succ ↦ ∑ i, f i.succ (x i))
          (LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ)))

/- Theorem 4.3: the conjugate of a finite separable sum of proper functions, evaluated
at the algebraic product dual determined by the coordinate dual vectors, is the sum
of the coordinate conjugates. -/
#check (conjugate_function_separable_sum_eq_sum_conjugate_function :
    ∀ {p : ℕ} {E : Fin p → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)),
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      ∑ i, conjugate_function (f i) (y i))

#check (lsum_toSpanSingleton_eq_dotProductEquiv :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (y : ι → ℝ),
    LinearMap.lsum ℝ (fun _ : ι ↦ ℝ) ℝ
        (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)) =
      dotProductEquiv ℝ ι y)
