import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Zeroless40

private theorem linear_expansion (a z n : ℕ) :
    ∃ q, (a + z) ^ (n + 1) = a ^ (n + 1) + (n + 1) * a ^ n * z + z ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(n + 1) * a ^ n + q * (a + z), ?_⟩
    rw [pow_succ (a + z) (n + 1), hq, pow_succ a (n + 1), pow_succ a n]
    ring

private theorem power_shift (m t r : ℕ) :
    let d := 47 + r
    let z := 2 ^ (4 + r) * 5 ^ (46 + r) * t
    (2 * (m + z)) ^ 40 ≡ (2 * m) ^ 40 + 10 ^ d * (m ^ 39 * t) [MOD 10 ^ (d + 1)] := by
  intro d z
  have two_linear : (2 : ℕ) ^ 40 * 8 * 2 ^ (4 + r) = 2 ^ d := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
    congr 1
    dsimp [d]
    omega
  have five_linear : 5 * (5 : ℕ) ^ (46 + r) = 5 ^ d := by
    rw [← pow_succ']
    congr 1
    dsimp [d]
    omega
  have linear : (2 : ℕ) ^ 40 * (40 * m ^ 39 * z) = 10 ^ d * (m ^ 39 * t) := by
    calc
      _ = ((2 : ℕ) ^ 40 * 8 * 2 ^ (4 + r)) * (5 * 5 ^ (46 + r)) * (m ^ 39 * t) := by
        dsimp only [z]
        ring
      _ = _ := by rw [two_linear, five_linear, ← mul_pow]; rfl
  have two_square : (2 : ℕ) ^ 40 * 2 ^ ((4 + r) * 2) = 2 ^ (d + 1) * 2 ^ r := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp [d]
    omega
  have five_square : (5 : ℕ) ^ ((46 + r) * 2) = 5 ^ (d + 1) * 5 ^ (44 + r) := by
    rw [← pow_add]
    congr 1
    dsimp [d]
    omega
  let w := 2 ^ r * 5 ^ (44 + r) * t ^ 2
  have square : (2 : ℕ) ^ 40 * z ^ 2 = 10 ^ (d + 1) * w := by
    calc
      _ = ((2 : ℕ) ^ 40 * 2 ^ ((4 + r) * 2)) * (5 ^ ((46 + r) * 2) * t ^ 2) := by
        dsimp only [z]
        simp only [mul_pow, ← pow_mul]
        ring
      _ = _ := by
        rw [two_square, five_square, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
        dsimp only [w]
        ring
  obtain ⟨q, hq⟩ := linear_expansion m z 39
  have expansion :
      (2 * (m + z)) ^ 40 = (2 * m) ^ 40 + 10 ^ d * (m ^ 39 * t) + 10 ^ (d + 1) * (w * q) := by
    rw [mul_pow, hq, Nat.mul_add, Nat.mul_add, linear,
      ← Nat.mul_assoc (2 ^ 40) (z ^ 2) q, square, mul_pow (2 : ℕ) m 40, Nat.mul_assoc]
  rw [expansion, Nat.add_comm ((2 * m) ^ 40 + 10 ^ d * (m ^ 39 * t))]
  exact Nat.ModEq.modulus_mul_add

private theorem digit_congr {x y d i : ℕ} (h : x ≡ y [MOD 10 ^ d]) (hi : i < d) :
    (x / 10 ^ i) % 10 = (y / 10 ^ i) % 10 := by
  have hd : (10 : ℕ) ^ (i + 1) ∣ 10 ^ d := pow_dvd_pow _ (by omega)
  have he := h.of_dvd hd
  change x % 10 ^ (i + 1) = y % 10 ^ (i + 1) at he
  rw [pow_succ] at he
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun a : ℕ => a / 10 ^ i) he

private theorem choices :
    ∀ a q : Fin 10, a.val % 2 = 1 → a.val % 5 ≠ 0 →
      ∃ t : Fin 10, (q.val + a.val ^ 39 * t.val) % 10 = 1 := by
  decide

private theorem choose_digit (m q : ℕ) (odd : m % 2 = 1) (five : m % 5 ≠ 0) :
    ∃ t : ℕ, (q + m ^ 39 * t) % 10 = 1 := by
  let a : Fin 10 := ⟨m % 10, Nat.mod_lt _ (by decide)⟩
  let c : Fin 10 := ⟨q % 10, Nat.mod_lt _ (by decide)⟩
  have ha2 : a.val % 2 = 1 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)).trans odd
  have ha5 : a.val % 5 ≠ 0 := by
    change (m % 10) % 5 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
  obtain ⟨t, ht⟩ := choices a c ha2 ha5
  have hm : m ≡ a.val [MOD 10] := (Nat.mod_modEq _ _).symm
  have hq : q ≡ c.val [MOD 10] := (Nat.mod_modEq _ _).symm
  have hg := hq.add ((hm.pow 39).mul (Nat.ModEq.refl t.val))
  exact ⟨t.val, hg.trans (show c.val + a.val ^ 39 * t.val ≡ 1 [MOD 10] from ht)⟩

private theorem seed_digits :
    ∀ i : Fin 47, ((2 * (2769 : ℕ)) ^ 40 / 10 ^ i.val) % 10 ≠ 0 := by
  decide

private theorem mod_shift {d a p t : ℕ} (h : d ∣ p) :
    (a + p * t) % d = a % d := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h t),
    Nat.add_zero, Nat.mod_mod]

/-- Every fixed decimal suffix length admits arbitrarily large eligible bases
whose fortieth powers have no zero in that suffix. -/
theorem arbitrary_suffix_survivors (threshold length : ℕ) :
    ∃ m ≥ threshold, 1 < m ∧ m % 2 = 1 ∧ m % 5 ≠ 0 ∧
      ∀ i < length, ((2 * m) ^ 40 / 10 ^ i) % 10 ≠ 0 := by
  have lift (r : ℕ) :
      ∃ m ≥ threshold, 1 < m ∧ m % 2 = 1 ∧ m % 5 ≠ 0 ∧
        ∀ i < 47 + r, ((2 * m) ^ 40 / 10 ^ i) % 10 ≠ 0 := by
    induction r with
    | zero =>
      let p := (10 : ℕ) ^ 47
      let m := 2769 + p * threshold
      have hlarge : threshold ≤ m :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < p)).trans (Nat.le_add_left _ _)
      have hm2 : m % 2 = 1 := mod_shift (by decide : 2 ∣ p)
      have hm5 : m % 5 ≠ 0 := by
        rw [show m % 5 = 2769 % 5 from mod_shift (by decide : 5 ∣ p)]
        decide
      have hm : m ≡ 2769 [MOD p] := mod_shift (dvd_refl _)
      have he := ((Nat.ModEq.refl (n := p) 2).mul hm).pow 40
      refine ⟨m, hlarge, (show 1 < 2769 by decide).trans_le (Nat.le_add_right _ _), hm2, hm5, ?_⟩
      intro i hi
      rw [digit_congr he hi]
      exact seed_digits ⟨i, hi⟩
    | succ r ih =>
      obtain ⟨m, hlarge, hm, odd, five, hdigits⟩ := ih
      let d := 47 + r
      let q := (2 * m) ^ 40 / 10 ^ d
      obtain ⟨t, ht⟩ := choose_digit m q odd five
      let z := 2 ^ (4 + r) * 5 ^ (46 + r) * t
      have hz2 : 2 ∣ z :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow (dvd_refl 2) (by omega)) _) _
      have hz5 : 5 ∣ z :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow (dvd_refl 5) (by omega)) _) _
      have hshift := power_shift m t r
      have hsame : (2 * m) ^ 40 + 10 ^ d * (m ^ 39 * t) ≡ (2 * m) ^ 40 [MOD 10 ^ d] := by
        rw [Nat.add_comm]
        exact Nat.ModEq.modulus_mul_add
      have hold : (2 * (m + z)) ^ 40 ≡ (2 * m) ^ 40 [MOD 10 ^ d] :=
        (hshift.of_dvd (pow_dvd_pow 10 (Nat.le_succ d))).trans hsame
      refine ⟨m + z, hlarge.trans (Nat.le_add_right _ _), hm.trans_le (Nat.le_add_right _ _), ?_, ?_, ?_⟩
      · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz2, Nat.add_zero, Nat.mod_mod, odd]
      · rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz5, Nat.add_zero, Nat.mod_mod]
      · intro i hi
        by_cases hilow : i < d
        · exact (digit_congr hold hilow).trans_ne (hdigits i hilow)
        · have hieq : i = d := by dsimp [d] at *; omega
          subst i
          rw [digit_congr hshift (Nat.lt_succ_self d), Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < (10 : ℕ)))]
          exact ht.trans_ne (by decide)
  obtain ⟨m, hlarge, hm, odd, five, hz⟩ := lift length
  exact ⟨m, hlarge, hm, odd, five, fun i hi => hz i (by omega)⟩

/-- At every suffix width, an entire arithmetic progression survives the sieve. -/
theorem suffix_progression (length : ℕ) :
    ∃ m > 1, ∀ k : ℕ,
      let a := m + 10 ^ (length + 1) * k
      a % 2 = 1 ∧ a % 5 ≠ 0 ∧
        ∀ i < length, ((2 * a) ^ 40 / 10 ^ i) % 10 ≠ 0 := by
  obtain ⟨m, _, hm, h2, h5, hd⟩ := arbitrary_suffix_survivors 2 length
  refine ⟨m, hm, ?_⟩
  intro k a
  let p := (10 : ℕ) ^ (length + 1)
  have hten : 10 ∣ p := pow_dvd_pow 10 (by omega : 1 ≤ length + 1)
  have hperiod : a ≡ m [MOD 10 ^ length] :=
    mod_shift (pow_dvd_pow 10 (Nat.le_succ length))
  have hpow := ((Nat.ModEq.refl (n := 10 ^ length) 2).mul hperiod).pow 40
  exact ⟨(mod_shift ((by decide : 2 ∣ 10).trans hten)).trans h2,
    fun hz => h5 ((mod_shift ((by decide : 5 ∣ 10).trans hten)).symm.trans hz),
    fun i hi => (digit_congr hpow hi).trans_ne (hd i hi)⟩


end Zeroless40

namespace Zeroless40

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

/-- For any two requested widths and base threshold, some eligible base has its
fortieth power beginning with that many nines and ending with nonzero digits. -/
theorem prefix_suffix_survivors (h len threshold : ℕ) :
    ∃ a ≥ threshold, 1 < a ∧ a % 2 = 1 ∧ a % 5 ≠ 0 ∧
      (∀ i < len, ((2*a)^40 / 10^i) % 10 ≠ 0) ∧
      ∃ s : ℕ, (10^h-1)*10^s ≤ (2*a)^40 ∧ (2*a)^40 < 10^h*10^s := by
  obtain ⟨m, hm, family⟩ := suffix_progression len
  let p := 10^(len+1)
  let d := 2*(p*m-m)
  let t := 40*d + m + threshold + 1
  let k := 5*10^(h+t) - m
  let a := m + p*k
  let e := len + 2 + t
  let x := 10^(h+e)
  have hp : 1 < p := Nat.one_lt_pow (by omega) (by decide)
  have hbig : t < 10^t := Nat.lt_pow_self (by decide)
  have hten : 10^t ≤ (10:ℕ)^(h+t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdom : 40*d + m + threshold + 1 < 10^(h+t) := hbig.trans_le hten
  have hk : k+m = 5*10^(h+t) := by dsimp only [k]; exact Nat.sub_add_cancel (by omega)
  have hpm : m ≤ p*m := (Nat.le_mul_of_pos_left m (by omega))
  have hdpos : 0 < d := by
    have := Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < m)
    dsimp [d]; omega
  have hab : 2*a+d = x := by
    have hsub := Nat.sub_add_cancel hpm
    have heq : x = 2*p*(5*10^(h+t)) := by
      dsimp [x,e,p]
      rw [show h+(len+2+t) = (len+1)+1+(h+t) by omega, pow_add, pow_succ]
      ring
    rw [heq, ← hk]
    dsimp [a,d]
    calc
      _ = 2*(p*k + ((p*m-m)+m)) := by ring
      _ = _ := by rw [hsub]; ring
  have hbound : 40*d ≤ 10^e := by
    have := Nat.pow_le_pow_right (n := 10) (by decide) (show t ≤ e by dsimp [e]; omega)
    have hdt : 40*d ≤ t := by dsimp only [t]; omega
    exact hdt.trans (hbig.le.trans this)
  have hgap := power_gap (2*a) d 39
  change (2*a+d)^40 ≤ (2*a)^40 + 40*d*(2*a+d)^39 at hgap
  rw [hab] at hgap
  let s := e + (h+e)*39
  have hscale : 10^s = 10^e*x^39 := by dsimp [s,x]; rw [pow_add, pow_mul]
  have hfull : 10^h*10^s = x^40 := by
    rw [hscale, ← Nat.mul_assoc, ← pow_add]
    change x*x^39 = x^40
    rw [pow_succ x 39, Nat.mul_comm]
  have hone : 1 ≤ (10:ℕ)^h := Nat.pow_pos (by decide)
  have hsplit : (10^h-1)*10^s + 10^s = x^40 := by
    rw [← hfull, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hone]
  have hsmall : 40*d*x^39 ≤ 10^s := hscale ▸ Nat.mul_le_mul_right _ hbound
  have hsize : threshold ≤ a := by
    have := Nat.le_mul_of_pos_left k (by omega : 0 < p)
    dsimp only [a]; omega
  obtain ⟨h2,h5,hd⟩ := family k
  refine ⟨a, hsize, hm.trans_le (Nat.le_add_right _ _), h2, h5, hd, s, ?_, ?_⟩
  · omega
  · rw [hfull]
    exact Nat.pow_lt_pow_left (by omega) (by decide)

end Zeroless40
