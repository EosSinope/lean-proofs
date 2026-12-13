import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
namespace ZerolessSparse

private theorem linear_expansion (a z n : ℕ) :
    ∃ q, (a + z) ^ (n + 1) = a ^ (n + 1) + (n + 1) * a ^ n * z + z ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(n + 1) * a ^ n + q * (a + z), ?_⟩
    rw [pow_succ (a + z) (n + 1), hq, pow_succ a (n + 1), pow_succ a n]
    ring

private theorem digit_congr {x y d i : ℕ} (h : x ≡ y [MOD 10 ^ d]) (hi : i < d) :
    (x / 10 ^ i) % 10 = (y / 10 ^ i) % 10 := by
  have hd : (10 : ℕ) ^ (i + 1) ∣ 10 ^ d := pow_dvd_pow _ (by omega)
  have he := h.of_dvd hd
  change x % 10 ^ (i + 1) = y % 10 ^ (i + 1) at he
  rw [pow_succ] at he
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun a : ℕ => a / 10 ^ i) he

private theorem zero_at {n j : ℕ} (hp : 0 < n/10^j) (hz : n/10^j%10 = 0) :
    0 ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hp hz
    rw [Nat.digits_def' (by decide) hp]
    simp [hz]
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hp hz
    rw [Nat.digits_def' (by decide) (by by_contra! h; simp [show n=0 by omega] at hp)]
    exact List.mem_cons_of_mem _ (ih hp hz)

/-- Prepending digits preserves one more power digit than the input congruence. -/
theorem extra_digit (x c t : ℕ) :
    (x+c*10^(t+1))^40 ≡ x^40 [MOD 10^(t+2)] := by
  obtain ⟨q,h⟩ := linear_expansion x (c*10^(t+1)) 39
  have he : (x+c*10^(t+1))^40 =
      10^(t+2)*(4*x^39*c+10^t*c^2*q)+x^40 := by
    calc
      _ = x^40+40*x^39*(c*10^(t+1))+(c*10^(t+1))^2*q := h
      _ = _ := by simp only [pow_succ (10 : ℕ) (t+1), pow_succ (10 : ℕ) t]; ring
  rw [he]
  exact Nat.ModEq.modulus_mul_add

theorem suffix_zero {x c t i : ℕ} (hi : i ≤ t+1)
    (hz : x^40/10^i%10 = 0) (hs : 10^i ≤ (x+c*10^(t+1))^40) :
    0 ∈ Nat.digits 10 ((x+c*10^(t+1))^40) := by
  apply zero_at ((Nat.div_pos (by assumption) (by positivity)))
  exact (digit_congr (extra_digit x c t) (by omega : i < t+2)).trans hz

private theorem perturb (p x M n : ℕ) (hm : p+x ≤ M) :
    (p+x)^(n+1) ≤ p^(n+1)+(n+1)*x*M^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (p+x)^(n+1+1) = (p+x)^(n+1)*p + (p+x)^(n+1)*x := by
        rw [pow_succ (p+x) (n+1)]; ring
      _ ≤ (p^(n+1)+(n+1)*x*M^n)*p + M^(n+1)*x :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
      _ = p^(n+1+1) + (n+1)*x*M^n*p + M^(n+1)*x := by ring
      _ ≤ p^(n+1+1) + (n+1)*x*M^n*M + M^(n+1)*x := by
        gcongr; omega
      _ = _ := by ring

/-- The first fractional digit after the scaled leading fortieth power is zero. -/
theorem prefix_zero {a r s : ℕ} (ha : 0 < a) (hr : r ≤ 10^(s+1))
    (small : 40*r*(a+1)^39 < 10^s) :
    0 ∈ Nat.digits 10 ((a*10^(s+1)+r)^40) := by
  let D := 10^(s+1)
  let N := (a*D+r)^40
  let E := 10^(s+39*(s+1))
  have hd : 0 < D := by dsimp [D]; positivity
  have he : 0 < E := by dsimp [E]; positivity
  have heq : E = 10^s*D^39 := by dsimp [E,D]; rw [pow_add, Nat.mul_comm 39, pow_mul]
  have base : (10*a^40)*E = (a*D)^40 := by
    rw [heq, mul_pow]; change _ = a^40*D^(39+1)
    rw [pow_succ D 39]; dsimp [D]; rw [pow_succ (10:ℕ) s]; ring
  have hlo : (10*a^40)*E ≤ N := by
    rw [base]; exact Nat.pow_le_pow_left (by omega) _
  have bound := perturb (a*D) r ((a+1)*D) 39 (by
    rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hr _)
  have tail : 40*r*((a+1)*D)^39 < E := by
    rw [mul_pow, heq, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right small (by positivity)
  have hhi : N < (10*a^40+1)*E := by
    rw [Nat.add_mul, one_mul, base]
    exact bound.trans_lt (Nat.add_lt_add_left tail _)
  have hlow := (Nat.le_div_iff_mul_le he).mpr hlo
  have hhigh := (Nat.div_lt_iff_lt_mul he).mpr hhi
  have hquot : N/E = 10*a^40 := by omega
  apply zero_at (j := s+39*(s+1))
  · change 0 < N/E; rw [hquot]; positivity
  · change N/E%10 = 0; rw [hquot]; simp
/-- Split the base into a leading block, g zeros, and a final block of width w. -/
theorem long_gap {a x h w g : ℕ} (ha : 0 < a) (hw : 0 < w)
    (hu : a < 10^h) (hx : x < 10^w)
    (gap : 39*w ≤ g ∨ 39*h+3 ≤ g) :
    0 ∈ Nat.digits 10 ((a*10^(w+g)+x)^40) := by
  rcases gap with low | high
  · obtain ⟨t,ht⟩ : ∃ t, w+g=t+1 := ⟨w+g-1, by omega⟩
    rw [ht, Nat.add_comm]
    apply suffix_zero (i := 40*w) (by omega)
    · have hlt : x^40 < 10^(40*w) := by
        rw [Nat.mul_comm 40, pow_mul]
        exact Nat.pow_lt_pow_left hx (by decide)
      simp [Nat.div_eq_of_lt hlt]
    · have hle : 10^(40*w) ≤ (10:ℕ)^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 10^(t+1) ≤ a*10^(t+1) := by
        simpa using Nat.mul_le_mul_right (10^(t+1)) ha
      exact hle.trans (hmul.trans ((Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)))
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le high
    let s := w+h*39+2+k
    have hj : w+g = s+1 := by dsimp [s]; omega
    rw [hj]
    apply prefix_zero ha
    · exact hx.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hb : (a+1)^39 ≤ (10^h)^39 := Nat.pow_le_pow_left (by omega) _
      calc
        40*x*(a+1)^39 ≤ 40*10^w*(10^h)^39 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx.le) hb
        _ = 40*10^(w+h*39) := by rw [pow_add, pow_mul]; ring
        _ < 10^(w+h*39+2) := by
          rw [pow_add (10:ℕ) (w+h*39) 2]
          have hp : 0 < (10:ℕ)^(w+h*39) := by positivity
          omega
        _ ≤ 10^s := Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
end ZerolessSparse
