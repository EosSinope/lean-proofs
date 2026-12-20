import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fluctuations of the signed count conditional on the outside of
a family of parallel-path patches. The argument allows arbitrary offsets. -/

namespace PivotalSpread
noncomputable section

/-- Average over k independent fair unit steps from x. -/
def walk : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | k+1, f, x => (walk k f (x-1) + walk k f (x+1))/2

theorem second (k : ℕ) (x : ℝ) :
    walk k (fun y => y^2) x = x^2 + k := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,ih,ih,Nat.cast_succ]
    ring

theorem fourth (k : ℕ) (x : ℝ) :
    walk k (fun y => y^4) x =
      x^4 + 6*(k:ℝ)*x^2 + 3*(k:ℝ)^2 - 2*k := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,ih,ih,Nat.cast_succ]
    ring

/-- A pointwise form of the second moment inequality, averaged over
a walk of any length. The test is fixed while the starting point varies. -/
private theorem majorize (k : ℕ) (x A : ℝ) (p : ℝ → ℝ)
    (test : ∀ y, 12*A*y^2 ≤ 6*A^2 + y^4 + 36*A^2*p y) :
    12*A*walk k (fun y => y^2) x ≤
      6*A^2 + walk k (fun y => y^4) x + 36*A^2*walk k p x := by
  induction k generalizing x with
  | zero => exact test x
  | succ k ih =>
    rw [walk,walk,walk]
    linarith only [ih (x-1),ih (x+1)]

/-- For every offset at least 1/12 of the outcomes lie at squared
distance k/2 or greater from zero. -/
theorem spread (k : ℕ) (hk : 0 < k) (x : ℝ) :
    1/12 ≤ walk k (fun y => if (k:ℝ) ≤ 2*y^2 then 1 else 0) x := by
  let A := x^2 + (k:ℝ)
  let p := fun y : ℝ => if (k:ℝ) ≤ 2*y^2 then (1:ℝ) else 0
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have lo : (k:ℝ) ≤ A := le_add_of_nonneg_left (sq_nonneg _)
  have pa := pos.trans_le lo
  have aux (y : ℝ) : 12*A*y^2 ≤ 6*A^2 + y^4 + 36*A^2*p y := by
    unfold p
    split
    · linarith only [sq_nonneg (y^2 - 6*A),sq_nonneg A]
    · rename_i h
      have u := mul_le_mul_of_nonneg_left ((not_le.mp h).le.trans lo) pa.le
      linarith only [u,sq_nonneg (y^2)]
  have l := majorize k x A p aux
  have up : walk k (fun y => y^4) x ≤ 3*A^2 := by
    rw [fourth]
    unfold A
    linarith only [pos,sq_nonneg (x^2)]
  rw [second] at l
  change 12*A*A ≤ _ at l
  change (1:ℝ)/12 ≤ walk k p x
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pa)
  linarith only [l,up]

open Finset

/-- A mixture of walks. The lengths and offsets can be arbitrarily
dependent. A first and a second moment estimate on the lengths suffice. -/
theorem mixture {Ω : Type*} (states : Finset Ω) (mass x : Ω → ℝ)
    (k : Ω → ℕ) {L C : ℝ} (pos : 0 < L)
    (prob : ∀ i ∈ states, 0 ≤ mass i) (one : ∑ i ∈ states, mass i = 1)
    (low : L ≤ ∑ i ∈ states, mass i * k i)
    (high : ∑ i ∈ states, mass i * (k i : ℝ)^2 ≤ C) :
    L^2 ≤ 48*C * ∑ i ∈ states, mass i *
      walk (k i) (fun y => if (k i : ℝ) ≤ 2*y^2 ∧ L ≤ 2*k i then 1 else 0) (x i) := by
  let f := fun (i : Ω) (y : ℝ) =>
    if (k i : ℝ) ≤ 2*y^2 ∧ L ≤ 2*k i then (1:ℝ) else 0
  have pn : ∀ i, ∀ n : ℕ, ∀ y, 0 ≤ walk n (f i) y := by
    intro i n
    induction n with
    | zero => intro y; simp only [walk,f]; split <;> norm_num
    | succ n ih =>
      intro y
      rw [walk]
      exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  have cp : 0 ≤ C :=
    le_trans (sum_nonneg fun i hi => mul_nonneg (prob i hi) (sq_nonneg _)) high
  have each (i) :
      4*C*L*(k i : ℝ) ≤
        2*C*L^2 + L^2*(k i : ℝ)^2 + 48*C^2 * walk (k i) (f i) (x i) := by
    by_cases h : L ≤ 2*(k i:ℝ)
    · have hp : 0 < k i := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
      have pr := spread (k i) hp (x i)
      have eq : f i = fun y : ℝ => if (k i:ℝ) ≤ 2*y^2 then 1 else 0 := by
        funext y
        simp [f,h]
      rw [eq]
      linarith only [mul_le_mul_of_nonneg_left pr (sq_nonneg C),
        sq_nonneg (L*(k i:ℝ)-2*C),mul_nonneg cp (sq_nonneg L)]
    · linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le (mul_nonneg cp pos.le),
        mul_nonneg (sq_nonneg L) (sq_nonneg (k i:ℝ)),
        mul_nonneg (sq_nonneg C) (pn i (k i) (x i))]
  have sumBound := sum_le_sum (s := states)
    (fun i hi => mul_le_mul_of_nonneg_left (each i) (prob i hi))
  simp only [mul_add] at sumBound
  have result : 4*C*L*(∑ i ∈ states, mass i * k i) ≤
      2*C*L^2*(∑ i ∈ states, mass i) + L^2*(∑ i ∈ states, mass i * (k i:ℝ)^2) +
      48*C^2*(∑ i ∈ states, mass i * walk (k i) (f i) (x i)) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum]
    simp only [sum_add_distrib] at sumBound
    simpa only [mul_comm,mul_left_comm,mul_assoc] using sumBound
  rw [one] at result
  have active : ∃ i ∈ states, 0 < mass i * (k i:ℝ) := by
    by_contra! h
    linarith only [low, pos, sum_nonpos h]
  obtain ⟨i,hi,yes⟩ := active
  have kp : 0 < (k i:ℝ) := pos_of_mul_pos_right yes (prob i hi)
  have strict : 0 < C := by
    have root : 0 < mass i * (k i:ℝ)^2 := by
      rw [sq,← mul_assoc]
      exact mul_pos yes kp
    exact root.trans_le ((single_le_sum
      (f := fun j => mass j * (k j:ℝ)^2)
      (fun j hj => mul_nonneg (prob j hj) (sq_nonneg _)) hi).trans high)
  change L^2 ≤ 48*C * ∑ i ∈ states, mass i * walk (k i) (f i) (x i)
  apply le_of_mul_le_mul_left _ strict
  linarith only [result,mul_le_mul_of_nonneg_left low (mul_nonneg cp pos.le),
    mul_le_mul_of_nonneg_left high (sq_nonneg L)]

end
end PivotalSpread
