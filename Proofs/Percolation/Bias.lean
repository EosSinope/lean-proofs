import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite certificate for all horizons of a killed transfer.
The kernels below are conditioned on survival through the remaining horizon.
The application to strip percolation and the integer checks are separate. -/

namespace CutBias
open Finset
noncomputable section

variable {α : Type*} [Fintype α]

private theorem common (p q c f : α → ℝ) (x : α) (B : ℝ)
    (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1)
    (pc : ∀ i, c i ≤ p i) (qc : ∀ i, c i ≤ q i)
    (osc : ∀ i j, f i - f j ≤ B) :
    (∑ i, p i * f i) - (∑ i, q i * f i) ≤ (1 - ∑ i, c i) * B := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ f ⟨x, mem_univ x⟩
  have lower : (∑ i, (q i - c i) * f j) ≤ ∑ i, (q i - c i) * f i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (sub_nonneg.mpr (qc i))
  have upper : (∑ i, (p i - c i) * f i) ≤ ∑ i, (p i - c i) * (f j + B) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by linarith only [osc i j]) (sub_nonneg.mpr (pc i))
  rw [← sum_mul, sum_sub_distrib, qm] at lower
  rw [← sum_mul, sum_sub_distrib, pm] at upper
  simp only [sub_mul, sum_sub_distrib] at lower upper
  linarith only [lower, upper]

/-- Two probability rows with a common part of mass 1-e differ on a
test by at most e times its oscillation. -/
theorem compare (p q c f : α → ℝ) (x : α) (B e : ℝ)
    (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1) (cm : ∑ i, c i = 1-e)
    (pc : ∀ i, c i ≤ p i) (qc : ∀ i, c i ≤ q i)
    (osc : ∀ i j, f i - f j ≤ B) :
    |(∑ i, p i * f i) - (∑ i, q i * f i)| ≤ e * B := by
  have h := common p q c f x B pm qm pc qc osc
  have g := common q p c f x B qm pm qc pc osc
  rw [cm, sub_sub_cancel] at h g
  exact abs_sub_le_iff.mpr ⟨h, g⟩

/-- Finite-to-infinite step. The kernels can vary with the horizon.
z 0 is the last computed expectation. The bound is uniform in j. -/
theorem tail (x : α) (K : ℕ → α → α → ℝ) (v a b : ℕ → α → ℝ)
    (z : ℕ → ℝ) (ρ ε B D : ℝ) (hr : ρ ≤ 1) (he : 0 ≤ ε)
    (hd : 0 ≤ D) (budget : ε*B ≤ ρ*D)
    (row : ∀ j i, ∑ k, K j i k = 1) (pos : ∀ j i k, 0 ≤ K j i k)
    (reset : ∀ j i, ρ ≤ K j i x)
    (step : ∀ j i, v (j+1) i = ∑ k, K j i k * v j k)
    (init : ∀ i k, v 0 i - v 0 k ≤ B)
    (ma : ∀ j, ∑ k, a j k = 1) (mb : ∀ j, ∑ k, b j k = 1)
    (pa : ∀ j k, 0 ≤ a j k) (ratio : ∀ j k, (1-ε)*a j k ≤ b j k)
    (left : ∀ j, z j = ∑ k, a j k * v j k)
    (right : ∀ j, z (j+1) = ∑ k, b j k * v j k) (j : ℕ) :
    |z j - z 0| ≤ D := by
  classical
  have hr' := sub_nonneg.mpr hr
  have osc (t : ℕ) (i k : α) : v t i - v t k ≤ (1-ρ)^t * B := by
    induction t generalizing i k with
    | zero => simpa using init i k
    | succ t ih =>
      let c := fun l => if l = x then ρ else (0:ℝ)
      have bound (u l : α) : c l ≤ K t u l := by
        unfold c
        split
        · subst l
          exact reset t u
        · exact pos t u l
      have mass : ∑ l, c l = 1 - (1-ρ) := by simp [c]
      rw [step, step, pow_succ', mul_assoc]
      exact (le_abs_self _).trans (compare _ _ c _ x _ _ (row t i) (row t k)
        mass (bound i) (bound k) ih)
  have total (t : ℕ) : |z t - z 0| ≤ D - (1-ρ)^t * D := by
    induction t with
    | zero => simp
    | succ t ih =>
      have mass : ∑ l, (1-ε)*a t l = 1-ε := by rw [← mul_sum, ma, mul_one]
      have ca (l : α) : (1-ε)*a t l ≤ a t l :=
        mul_le_of_le_one_left (pa t l) (sub_le_self _ he)
      have one : |z (t+1) - z t| ≤ ε*((1-ρ)^t * B) := by
        rw [right, left t]
        exact compare _ _ _ _ x _ _ (mb t) (ma t) mass (ratio t) ca (osc t)
      have cost := mul_le_mul_of_nonneg_left budget (pow_nonneg hr' t)
      rw [pow_succ]
      linarith only [abs_sub_le (z (t+1)) (z t) (z 0), one, ih, cost]
  exact (total j).trans (sub_le_self _ (mul_nonneg (pow_nonneg hr' j) hd))

/-- Transfer a strict comparison of two ratios through simultaneous
additive errors. This statement does not require the numerators to
be nonnegative. -/
theorem determinant {g p h q g' p' h' q' m d : ℝ} (dm : 0 ≤ m) (dd : 0 ≤ d)
    (Q : |q| ≤ 1) (P : |p| ≤ 1) (G : |g'| ≤ m) (H : |h'| ≤ m)
    (eg : |g-g'| ≤ m*d) (eh : |h-h'| ≤ m*d)
    (ep : |p-p'| ≤ d) (eq : |q-q'| ≤ d)
    (margin : 4*m*d < g*q-h*p) : h'*p' < g'*q' := by
  have t1 : (g-g')*q ≤ m*d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul eg Q (abs_nonneg _) (mul_nonneg dm dd)).trans (mul_one _).le
  have t2 : g'*(q-q') ≤ m*d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul G eq (abs_nonneg _) dm
  have t3 : -(m*d) ≤ (h-h')*p := by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact (mul_le_mul eh P (abs_nonneg _) (mul_nonneg dm dd)).trans (mul_one _).le
  have t4 : -(m*d) ≤ h'*(p-p') := by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul H ep (abs_nonneg _) dm
  linarith only [t1,t2,t3,t4,margin]

/-- A component sees t possible exits to the sink and d other slots.
All t+d source links and all t terminal links are fresh fair bits. -/
theorem boundary (t d : ℕ) :
    let A := ((t:ℤ)+d) * (2^t - 1)
    let E := (t:ℤ) * (2^(t+d) - 1)
    let W := (d:ℤ) * (2^t - 1)
    A + W ≤ E ∧ 3*W ≤ E := by
  dsimp
  have two (n : ℕ) : (n:ℤ) ≤ 2^n - 1 ∧ 3*(n:ℤ) ≤ 1 + 2*(2^n - 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      constructor <;> linarith [ih.1]
  rcases t with _ | t
  · simp
  have q : 0 ≤ (2:ℤ)^(t+1) - 1 :=
    (Int.natCast_nonneg (t+1)).trans (two (t+1)).1
  have z : 2*((2:ℤ)^(t+1) - 1) ≤ ((t+1:ℕ):ℤ)*2^(t+1) := by
    cases t with
    | zero => norm_num
    | succ k =>
      have l : (2:ℤ) ≤ ((k+1+1:ℕ):ℤ) := by omega
      linarith only [mul_le_mul_of_nonneg_right l (pow_nonneg (by decide : (0:ℤ) ≤ 2) (k+1+1))]
  have extra := mul_le_mul_of_nonneg_right z
    ((Int.natCast_nonneg d).trans (two d).1)
  have more := mul_le_mul_of_nonneg_right (two d).1 q
  have enough := mul_le_mul_of_nonneg_right (two d).2 q
  have base := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ ((t+1:ℕ):ℤ) by omega) q
  rw [pow_add (2:ℤ) (t+1) d]
  constructor <;> linarith only [extra, more, enough, base]

end
end CutBias
