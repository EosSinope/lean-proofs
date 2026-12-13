import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ZerolessDensity
open scoped BigOperators

abbrev Digit := Fin 9
def value : List Digit → ℕ
  | [] => 0
  | d :: ds => d.val + 1 + 10 * value ds

def legal (a u : ℕ) : List Digit → Prop
  | [] => True
  | d :: ds => 2 ∣ a+(d.val+1)*u ∧ legal ((a+(d.val+1)*u)/2) (5*u) ds

theorem legal_iff (ds : List Digit) (a u : ℕ) :
    legal a u ds ↔ 2^ds.length ∣ a+u*value ds := by
  induction ds generalizing a u with
  | nil => simp [legal,value]
  | cons d ds ih =>
    simp only [legal,List.length_cons,value,pow_succ',ih]
    let t := a+(d.val+1)*u
    have eq : a+u*(d.val+1+10*value ds) = t+2*((5*u)*value ds) := by dsimp [t]; ring
    rw [eq]
    change 2 ∣ t ∧ 2 ^ ds.length ∣ t / 2 + 5*u*value ds ↔ _
    constructor
    · rintro ⟨⟨z,hz⟩,⟨k,hk⟩⟩
      refine ⟨k,?_⟩
      have hh : t = 2*(t/2) := by omega
      calc
        t+2*(5*u*value ds) = 2*(t/2+5*u*value ds) := by omega
        _ = _ := by rw [hk]; ring
    · rintro ⟨k,hk⟩
      rw [Nat.mul_assoc 2 (2^ds.length) k] at hk
      exact ⟨by omega, ⟨k, by omega⟩⟩

def weight (a : ℕ) : ℕ := if a%2=0 then 32 else 41
def step (t : ℕ) : ℕ := if t%2=0 then weight (t/2) else 0

private theorem step_mod (t : ℕ) : step t = step (t%4) := by
  simp only [step,weight]
  have h : t%2=(t%4)%2 := by omega
  have h' : (t/2)%2=(t%4/2)%2 := by omega
  rw [h,h']

theorem transition (a u : ℕ) (hu : u%4=1) :
    16*(∑ d : Digit, step (a+(d.val+1)*u)) ≤ 73*weight a := by
  have hf : ∀ i : Fin 4,
      16*(∑ d : Digit, step ((i.val+(d.val+1))%4)) ≤ 73*weight i.val := by decide
  have hs (d : Digit) : step (a+(d.val+1)*u) = step ((a%4+(d.val+1))%4) := by
    conv_lhs => rw [step_mod]
    congr 1
    have hu' : u = 4*(u/4)+1 := by omega
    rw [hu']
    have h : a+(d.val+1)*(4*(u/4)+1) = a%4+(d.val+1)+4*(a/4+(d.val+1)*(u/4)) := by
      have ha : a%4+4*(a/4)=a := by omega
      calc
        _ = (a%4+4*(a/4))+(d.val+1)*(4*(u/4)+1) := by rw [ha]
        _ = _ := by ring
    rw [h]; omega
  simp_rw [hs]
  have hw : weight a = weight (a%4) := by unfold weight; rw [show (a%4)%2=a%2 by omega]
  rw [hw]
  exact hf ⟨a%4, Nat.mod_lt _ (by decide)⟩

def count (a u : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ d : Digit, if (a+(d.val+1)*u)%2=0 then count ((a+(d.val+1)*u)/2) (5*u) k else 0

theorem count_bound (k a u : ℕ) (hu : u%4 = 1) :
    32*16^k*count a u k ≤ 73^k*weight a := by
  induction k generalizing a u with
  | zero => simp [count,weight]; split <;> decide
  | succ k ih =>
    have hu' : (5*u)%4=1 := by omega
    let t (d : Digit) := a+(d.val+1)*u
    let child (d : Digit) := if t d%2=0 then count (t d/2) (5*u) k else 0
    have each (d : Digit) : (32*16^k)*child d ≤ 73^k*step (t d) := by
      dsimp only [child,step]; split
      · exact ih _ _ hu'
      · simp
    calc
      _ = 16*((32*16^k)* ∑ d : Digit, child d) := by change 32*16^(k+1)*(∑ d : Digit, child d) = _; ring
      _ ≤ 16*(73^k * ∑ d : Digit, step (t d)) := by
        apply Nat.mul_le_mul_left
        simp only [Finset.mul_sum]; exact Finset.sum_le_sum (fun d _ => each d)
      _ = 73^k*(16* ∑ d : Digit, step (t d)) := by ring
      _ ≤ 73^k*(73*weight a) := Nat.mul_le_mul_left _ (transition a u hu)
      _ = _ := by ring

theorem geometric_margin : (73:ℕ)^40 < 2*72^40 := by decide
/-- Sum one value over each ordered word on the nine nonzero digits. -/
def sumWords : ℕ → (List Digit → ℕ) → ℕ
  | 0, f => f []
  | k+1, f => ∑ d : Digit, sumWords k (fun ds => f (d::ds))

private theorem sumWords_zero (k : ℕ) : sumWords k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumWords,ih]

def indicator (a u : ℕ) (ds : List Digit) : ℕ :=
  if 2^ds.length ∣ a+u*value ds then 1 else 0

private theorem next_indicator (a u : ℕ) (d : Digit) (ds : List Digit) :
    indicator a u (d::ds) =
      if (a+(d.val+1)*u)%2=0 then indicator ((a+(d.val+1)*u)/2) (5*u) ds else 0 := by
  let t := a+(d.val+1)*u
  have hh : 2^(d::ds).length ∣ a+u*value (d::ds) ↔
      t%2=0 ∧ 2^ds.length ∣ t/2+(5*u)*value ds := by
    rw [← legal_iff, legal, legal_iff]
    change (2 ∣ t ∧ _) ↔ _
    rw [Nat.dvd_iff_mod_eq_zero]
  dsimp only [indicator]
  change (if _ then 1 else 0) = if t%2=0 then (if _ then 1 else 0) else 0
  simp only [hh]
  by_cases h : t%2=0
  · simp [h]; rfl
  · simp [h]

theorem literal_count (k a u : ℕ) : sumWords k (indicator a u) = count a u k := by
  induction k generalizing a u with
  | zero => simp [sumWords,indicator,value,count]
  | succ k ih =>
    simp only [sumWords, count]
    apply Finset.sum_congr rfl
    intro d _
    simp_rw [next_indicator]
    by_cases h : (a+(d.val+1)*u)%2=0
    · simp [h,ih]
    · simp [h,sumWords_zero]

theorem nonzero_words_divisible_by_two_pow (m : ℕ) :
    16^m*sumWords m (indicator 0 1) ≤ 73^m := by
  rw [literal_count]
  have h := count_bound m 0 1 (by decide)
  change 32*16^m*count 0 1 m ≤ 73^m*32 at h
  rw [Nat.mul_assoc, Nat.mul_comm (73^m) 32] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8192
theorem five_block_margin : (5^11*976:ℕ)^40 < 5^11*9^440 := by norm_num1
theorem mask_budget_10000 : (361:ℕ)^1443*360^4 < 10^12*360^1443 := by norm_num1
theorem mask_budget_2000 : (73:ℕ)^1443*72^20 < 10^46*72^1443 := by norm_num1
end ZerolessDensity
