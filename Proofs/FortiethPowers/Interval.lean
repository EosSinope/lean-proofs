import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Zeroless40

def Leading (b : ℕ) : Prop :=
  ∀ A s i q : ℕ, A * 10^s ≤ b → b < (A+1)*10^s →
    q*10^i ≤ A^40 → (A+1)^40 ≤ (q+1)*10^i → 0 < q → q%10 ≠ 0

def Suffix (m : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 40 → 10^d ≤ (2*m)^40 →
    let r := ((2*(m % 5^(d-1)))^40) % 10^d
    10^(d-1) ≤ r ∧ 0 ∉ Nat.digits 10 r

/-- All the coarser base-prefix cells are implied by the cell with A=b and s=0. -/
theorem leading_iff_endpoints (b : ℕ) : Leading b ↔
    ∀ i q : ℕ, q*10^i ≤ b^40 → (b+1)^40 ≤ (q+1)*10^i → 0 < q → q%10 ≠ 0 := by
  constructor
  · intro h i q hl hu
    exact h b 0 i q (by simp) (by simp) hl hu
  · intro h A s i q hlo hhi hl hu hq
    have sc (a : ℕ) : (a*10^s)^40 = a^40 * 10^(s*40) := by rw [mul_pow, pow_mul]
    apply h (i+s*40) q _ _ hq
    · rw [pow_add, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ hl).trans ((sc A) ▸ Nat.pow_le_pow_left hlo 40)
    · rw [pow_add, ← Nat.mul_assoc]
      have hh := Nat.pow_le_pow_left (show b+1 ≤ (A+1)*10^s by omega) 40
      rw [sc] at hh
      exact hh.trans (Nat.mul_le_mul_right _ hu)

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

theorem leading_of_witness {b w : ℕ} (hl : b^40 ≤ w) (hu : w < (b+1)^40)
    (hw : 0 ∉ Nat.digits 10 w) : Leading b := by
  apply (leading_iff_endpoints b).mpr
  intro i q lo hi hq hz
  have hp : (0:ℕ) < 10^i := Nat.pow_pos (by decide)
  have a := (Nat.le_div_iff_mul_le hp).mpr (lo.trans hl)
  have z := (Nat.div_lt_iff_lt_mul hp).mpr (hu.trans_le hi)
  have he : w/10^i = q := by omega
  exact hw (zero_at (he ▸ hq) (he ▸ hz))

private theorem append_nines (a k : ℕ) (ha : 0 ∉ Nat.digits 10 a) :
    0 ∉ Nat.digits 10 ((a+1)*10^k-1) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    have hp : 0 < (a+1)*10^k := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    rw [pow_succ, ← Nat.mul_assoc]
    rw [Nat.digits_def' (by decide) (by omega)]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by rwa [show ((a+1)*10^k*10-1)/10 = (a+1)*10^k-1 by omega]⟩

private theorem witness_digits (k s : ℕ) :
    0 ∉ Nat.digits 10 ((10^(k+6)-221511)*10^s-1) := by
  let z := 10^k-1
  have hz : 0 ∉ Nat.digits 10 z := by simpa [z] using append_nines 0 k (by decide)
  have hc := Nat.digits_append_digits (m := z) (n := 778488) (by decide : 0 < 10)
  have hlen : (Nat.digits 10 778488).length = 6 := by decide
  rw [hlen] at hc
  have hn : 0 ∉ Nat.digits 10 (778488+10^6*z) := by
    rw [← hc, List.mem_append]; exact not_or.mpr ⟨by decide, hz⟩
  have hpow : 0 < (10:ℕ)^k := Nat.pow_pos (by decide)
  have he : 10^(k+6)-221511 = (778488 + 10^6*z)+1 := by rw [pow_add]; dsimp [z]; omega
  rw [he]
  exact append_nines _ _ hn

private theorem linear_expansion (a z n : ℕ) :
    ∃ q, (a + z) ^ (n + 1) = a ^ (n + 1) + (n + 1) * a ^ n * z + z ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(n + 1) * a ^ n + q * (a + z), ?_⟩
    rw [pow_succ (a + z) (n + 1), hq, pow_succ a (n + 1), pow_succ a n]
    ring

private theorem power_gap (b d n : ℕ) :
    (b+d)^(n+1) ≤ b^(n+1) + (n+1)*d*(b+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := b+d
    have h := Nat.mul_le_mul_right x ih
    have hpow : b^(n+1) ≤ x^(n+1) := Nat.pow_le_pow_left (by dsimp [x]; omega) _
    calc
      x^(n+1+1) = x^(n+1)*x := pow_succ _ _
      _ ≤ (b^(n+1) + (n+1)*d*x^n)*x := h
      _ = b^(n+1+1) + b^(n+1)*d + (n+1)*d*x^(n+1) := by
        rw [pow_succ b (n+1), pow_succ x n]; dsimp [x]; ring
      _ ≤ b^(n+1+1) + x^(n+1)*d + (n+1)*d*x^(n+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right d hpow) _) _
      _ = _ := by ring

private theorem witness_between {x b : ℕ} (hx : 10^12 ≤ x) (hb : b+5538=x) :
    b^40 ≤ (x-221511)*x^39-1 ∧ (x-221511)*x^39-1 < (b+1)^40 := by
  let R := x^39
  have hr : 0 < R := Nat.pow_pos (by omega)
  have hc : (x-221511)+221511=x := by omega
  have hfull : (x-221511)*R + 221511*R = x^40 := by
    rw [← Nat.add_mul, hc, pow_succ x 39, Nat.mul_comm]
  have hE := Nat.mul_le_mul_right (x^38) (show (221520*215982 : ℕ) ≤ x by omega)
  have hr' : x*x^38=R := by exact (pow_succ' x 38).symm
  rw [hr'] at hE
  have hgap := power_gap b 5538 38
  rw [hb] at hgap
  change R ≤ b^39 + 215982*x^38 at hgap
  obtain ⟨v,hv⟩ := linear_expansion b 5538 39
  rw [hb] at hv
  have hl : b^40+221520*b^39 ≤ x^40 := by
    rw [hv]
    have eq1 : 40*b^39*5538=221520*b^39 := by ring
    change _ ≤ b^40+40*b^39*5538+5538^2*v
    rw [eq1]; omega
  have hupper := power_gap (b+1) 5537 39
  rw [show b+1+5537=x by omega] at hupper
  change x^40 ≤ (b+1)^40 + 221480*R at hupper
  have combine (R V E A B S P : ℕ) (hp : 0 < R) (h0 : P + 221511*R = S)
      (h1 : 47844332640*E ≤ R) (h2 : R ≤ V+215982*E)
      (h3 : A+221520*V ≤ S) (h4 : S ≤ B+221480*R) : A ≤ P-1 ∧ P-1 < B := by
    constructor <;> omega
  exact combine R (b^39) (x^38) (b^40) ((b+1)^40) (x^40) ((x-221511)*R)
    hr hfull hE hgap hl hupper

private theorem residue_before {n x d M : ℕ} (h : n+d=x) (hd : d≤M) (hx : M ∣ x) :
    n ≡ M-d [MOD M] := by
  apply Nat.ModEq.add_right_cancel' d
  rw [h, Nat.sub_add_cancel hd]
  exact (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).symm

/-- An even power of a base just below a multiple of M shares the residue
of the corresponding positive offset. -/
theorem even_power_reflect {M b d : ℕ} (h : M ∣ b+d) (hd : d ≤ b) (n : ℕ) :
    b^(2*n) ≡ d^(2*n) [MOD M] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : (d+t)^2 = d^2 + ((d+t)+d)*t := by ring
  have hs : (d+t)^2 ≡ d^2 [MOD M] := by
    change (d+t)^2 % M = d^2 % M
    rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h t),
      Nat.add_zero, Nat.mod_mod]
  simpa only [pow_mul] using hs.pow n

private theorem negative_seed : ∀ i : Fin 41, 2 ≤ i.val →
    let r := ((2*((10^150-2769) % 5^(i.val-1)))^40) % 10^i.val
    10^(i.val-1) ≤ r ∧ 0 ∉ Nat.digits 10 r := by decide

/-- Both exact H1 filters pass, but every position from 150 to k+150 is zero. -/
theorem full_sieve_survivors (k : ℕ) :
    let m := 5*10^(k+150)-2769
    let b := 2*m
    b = 10^(k+151)-5538 ∧ 1 < m ∧ ¬2 ∣ m ∧ ¬5 ∣ m ∧
    Suffix m ∧ Leading b ∧ (∀ j, 150 ≤ j → j < k+151 →
      0 < b^40/10^j ∧ b^40/10^j%10=0) ∧
    0 ∈ Nat.digits 10 (b^40) := by
  intro m b
  let x := 10^(k+151)
  have hten : (10:ℕ)^150 ≤ 10^(k+150) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : m+2769 = 5*10^(k+150) := by dsimp only [m]; exact Nat.sub_add_cancel (by omega)
  have hb : b+5538=x := by
    dsimp only [b,x]
    rw [show k+151=(k+150)+1 by omega, pow_succ]
    omega
  have hxb : (10:ℕ)^151 ≤ x := Nat.pow_le_pow_right (by decide) (by omega : 151 ≤ k+151)
  have hmres := residue_before hm (by decide : 2769 ≤ (10:ℕ)^150)
    (dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega : 150 ≤ k+150)) 5)
  have odd := hmres.of_dvd (by decide : 2 ∣ (10:ℕ)^150)
  have five := hmres.of_dvd (by decide : 5 ∣ (10:ℕ)^150)
  have hodd : ¬2 ∣ m := by
    change m%2 = _ at odd; intro h; rw [Nat.mod_eq_zero_of_dvd h] at odd; revert odd; decide
  have hfive : ¬5 ∣ m := by
    change m%5 = _ at five; intro h; rw [Nat.mod_eq_zero_of_dvd h] at five; revert five; decide
  have hs : Suffix m := by
    intro d hd h40 _
    have hmod := hmres.of_dvd ((pow_dvd_pow 5 (show d-1≤39 by omega)).trans
      (by decide : 5^39 ∣ (10:ℕ)^150))
    dsimp only
    rw [show m % 5^(d-1) = _ from hmod]
    exact negative_seed ⟨d, by omega⟩ hd
  have hw := witness_between (show 10^12 ≤ x by omega) hb
  have hdig := witness_digits (k+145) ((k+151)*39)
  have hleading : Leading b := by
    apply leading_of_witness hw.1 hw.2
    simpa only [x, show k+145+6=k+151 by omega, pow_mul] using hdig
  have hdvd : x ∣ b+5538 := by rw [hb]
  have same := even_power_reflect hdvd (by omega) 20
  have block (j : ℕ) (hj : 150 ≤ j) (hlt : j < k+151) :
      0 < b^40/10^j ∧ b^40/10^j%10 = 0 := by
    have low : (10:ℕ)^150 ≤ 10^j := Nat.pow_le_pow_right (by decide) hj
    have top : (10:ℕ)^j ≤ x := Nat.pow_le_pow_right (by decide) (by omega : j ≤ k+151)
    have h2 := Nat.mul_le_mul_right b (show 2 ≤ b by omega)
    have h40 : b^2 ≤ b^40 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_two] at h40
    refine ⟨Nat.div_pos (by omega) (Nat.pow_pos (by decide)), ?_⟩
    have r := same.of_dvd (pow_dvd_pow 10 (show j+1 ≤ k+151 by omega))
    have small : 5538^40 < (10:ℕ)^j := (by decide : 5538^40 < (10:ℕ)^150).trans_le low
    have up : (10:ℕ)^j ≤ 10^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.mod_mul_right_div_self, ← pow_succ]
    change b^40 % 10^(j+1) = 5538^40 % 10^(j+1) at r
    rw [r, Nat.mod_eq_of_lt (small.trans_le up), Nat.div_eq_of_lt small]
  have first := block 150 (by omega) (by omega)
  exact ⟨by omega, by omega, hodd, hfive, hs, hleading, block, zero_at first.1 first.2⟩


end Zeroless40
