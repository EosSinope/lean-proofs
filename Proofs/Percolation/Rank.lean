import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RankPin
noncomputable section

def LC (f : ℕ → ℝ) : Prop :=
  ∀ i, f i * f (i+2) ≤ f (i+1)^2

def avg (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1)) / 2

lemma avg_lc {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) (mon : Monotone f) (h : LC f) :
    LC (avg f) := by
  intro i
  have ha := pos i
  have hb := pos (i+1)
  have hc := pos (i+2)
  have hd := pos (i+3)
  have ab := mon (show i ≤ i+1 by omega)
  have bc := mon (show i+1 ≤ i+2 by omega)
  have e : f i * f (i+3) ≤ f (i+1) * f (i+2) := by
    rcases hb.eq_or_lt with q | q
    · have h0 := le_antisymm (ab.trans q.ge) ha
      rw [h0,← q,zero_mul,zero_mul]
    apply le_of_mul_le_mul_left _ (mul_pos q (q.trans_le bc))
    have step := mul_le_mul (h i) (h (i+1)) (mul_nonneg hb hd) (sq_nonneg _)
    linarith only [step]
  simp only [avg]
  linarith only [h i,h (i+1),e]

def smooth (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => avg (smooth f n)

theorem smooth_lc {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) (mon : Monotone f) (h : LC f)
    (n : ℕ) : (∀ i, 0 ≤ smooth f n i) ∧ Monotone (smooth f n) ∧ LC (smooth f n) := by
  induction n with
  | zero => exact ⟨pos,mon,h⟩
  | succ n ih =>
    obtain ⟨p,m,l⟩ := ih
    refine ⟨fun i => div_nonneg (add_nonneg (p i) (p (i+1))) (by norm_num),
      fun i j le => ?_, avg_lc p m l⟩
    exact div_le_div_of_nonneg_right (add_le_add (m le) (m (Nat.succ_le_succ le))) (by norm_num)

def P (f : ℕ → ℝ) (M k : ℕ) := smooth f (M-k) k

theorem pin_lc {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) (mon : Monotone f) (h : LC f)
    (M k : ℕ) (hk : k+2 ≤ M) :
    P f M k * P f M (k+2) ≤ P f M (k+1)^2 := by
  have l := (smooth_lc pos mon h (M-(k+2))).2.2 k
  unfold P
  rw [show M-k=M-(k+2)+1+1 by omega, show M-(k+1)=M-(k+2)+1 by omega]
  simp only [smooth,avg]
  linarith only [l]

lemma ratio {g : ℕ → ℝ} {M : ℕ} (p : ∀ i, i ≤ M → 0 < g i)
    (l : ∀ i, i+2 ≤ M → g i * g (i+2) ≤ g (i+1)^2) {i j : ℕ}
    (ij : i ≤ j) (jm : j + 1 ≤ M) :
    g (j+1) * g i ≤ g (i+1) * g j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    apply le_of_mul_le_mul_left _ (p j (by omega))
    have step := mul_le_mul_of_nonneg_right (l j jm) (p i (by omega)).le
    have step' := mul_le_mul_of_nonneg_left (ih (by omega)) (p (j+1) (by omega)).le
    linarith only [step,step']

theorem normalized {g : ℕ → ℝ} {M : ℕ} (p : ∀ i, i ≤ M → 0 < g i)
    (l : ∀ i, i+2 ≤ M → g i * g (i+2) ≤ g (i+1)^2) (i j : ℕ)
    (le : i+j ≤ M) : g (i+j) / g 0 ≤ (g i / g 0) * (g j / g 0) := by
  have pos := p 0 (Nat.zero_le _)
  have aux : g (i+j) * g 0 ≤ g i * g j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have t := ratio p l (show j ≤ i+j by omega) le
      apply le_of_mul_le_mul_left _ (p j (by omega))
      have a := mul_le_mul_of_nonneg_right t pos.le
      have b := mul_le_mul_of_nonneg_left (ih (by omega)) (p (j+1) (by omega)).le
      rw [← Nat.add_assoc]
      linarith only [a,b]
  rw [div_mul_div_comm, div_le_div_iff₀ pos (mul_pos pos pos)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right aux pos.le

theorem sufficient {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) (mon : Monotone f) (h : LC f)
    (M : ℕ) (hm : 0 < P f M 0) (i j : ℕ) (le : i+j ≤ M) :
    P f M (i+j) / P f M 0 ≤ (P f M i / P f M 0) * (P f M j / P f M 0) := by
  have p (k : ℕ) (km : k ≤ M) : 0 < P f M k := by
    induction k with
    | zero => exact hm
    | succ k ih =>
      refine (ih (by omega)).trans_le ?_
      have m := (smooth_lc pos mon h (M-(k+1))).2.1 (show k ≤ k+1 by omega)
      unfold P
      rw [show M-k=M-(k+1)+1 by omega]
      simp only [smooth, avg]
      linarith only [m]
  exact normalized p (pin_lc pos mon h M) i j le

/-- The transformation may be given by its recurrence.
For a finite rank sequence, extend it constantly after the final entry.
Only the entries indexed from 0 to M contribute to the asserted inequality. -/
theorem rank_criterion (Q : ℕ → ℕ → ℝ)
    (step : ∀ s i, Q (s+1) i = (Q s i + Q s (i+1)) / 2)
    (pos : ∀ k, 0 ≤ Q 0 k) (mon : Monotone (Q 0))
    (h : ∀ k, Q 0 k * Q 0 (k+2) ≤ (Q 0 (k+1))^2)
    (M : ℕ) (hm : 0 < Q M 0) (i j : ℕ) (le : i+j ≤ M) :
    Q (M-(i+j)) (i+j) / Q M 0 ≤
      (Q (M-i) i / Q M 0) * (Q (M-j) j / Q M 0) := by
  have eq (s : ℕ) : Q s = smooth (Q 0) s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      funext k
      rw [step, ih]
      rfl
  have z : 0 < P (Q 0) M 0 := by
    unfold P
    rw [Nat.sub_zero, ← eq]
    exact hm
  have ans := sufficient pos mon h M z i j le
  simpa only [P, Nat.sub_zero, ← eq] using ans

end
end RankPin
