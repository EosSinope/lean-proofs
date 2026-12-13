import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp Hurwitz bounds from Riemann-Hurwitz

Question by Alex Townsend-Teague, https://mathoverflow.net/questions/354074
Adapted from the statement by @kent234535. Proof by @EosSinope.

Each cone contributes at least one half. The first possible positive excess
over that baseline is one sixth. Only a sphere with three cone points can
have positive deficit with baseline below zero. Ordering its cone orders
reduces the sharp bound to the hyperbolic triangle (2, 3, 7).
The gap theorems identify both exceptional signatures up to permutation.
-/

namespace Hurwitz

/-- Magnitude |χ(S_{g,n})| = 2g + n - 2 of the Euler characteristic of a surface S_{g,n}
with 2g + n > 2. -/
def negEuler (g n : ℕ) : ℕ :=
  2 * g + n - 2

/-- Total cone-point contribution ∑ (1 - 1/m_i) of a list of cone orders. -/
def coneContrib (ms : List ℕ) : ℚ :=
  (ms.map (fun m : ℕ => (1 : ℚ) - (m : ℚ)⁻¹)).sum

/-- Negative orbifold Euler characteristic -χ^orb(O) = 2g' + n' - 2 + ∑ (1 - 1/m_i)
of a 2-orbifold of genus g', n' punctures, and cone point orders ms. -/
def negOrbEuler (g' n' : ℕ) (ms : List ℕ) : ℚ :=
  (2 * g' + n' : ℚ) - 2 + coneContrib ms

/-- The Riemann-Hurwitz equation |χ(S_{g,n})| = N · (-χ^orb(O)) for a degree-N branched
orbifold cover S_{g,n} → O(g', n'; ms). -/
def SatisfiesRH (g n N g' n' : ℕ) (ms : List ℕ) : Prop :=
  ((2 * g + n : ℚ) - 2) = (N : ℚ) * negOrbEuler g' n' ms

private theorem invBound {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    (m : ℚ)⁻¹ ≤ (d : ℚ)⁻¹ := by
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  have hl : (d : ℚ) ≤ m := by exact_mod_cast hm
  exact (inv_le_inv₀ (hp.trans_le hl) hp).mpr hl

/-- Either all orders are two, or the excess above half the length is at least 1/6. -/
private theorem halfGap (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    coneContrib ms = (ms.length : ℚ) / 2 ∨
    (ms.length : ℚ) / 2 + 1/6 ≤ coneContrib ms := by
  induction ms with
  | nil => left; simp [coneContrib]
  | cons m ms ih =>
    simp only [List.forall_mem_cons] at hm
    have e : coneContrib (m :: ms) = 1 - (m : ℚ)⁻¹ + coneContrib ms := by
      simp [coneContrib]
    rw [e, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases ih hm.2 with he | he
    · by_cases h : m = 2
      · left; rw [h, he]; norm_num; ring
      · right
        have h3 := invBound (d := 3) (by decide) (show 3 ≤ m by omega)
        norm_num at h3
        linarith
    · right
      have h2 := invBound (by decide) hm.1
      norm_num at h2
      linarith

/-- The only hyperbolic triangle with deficit strictly below 1/24. -/
private theorem smallTriangle {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1)
    (hs : 23/24 < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    a = 2 ∧ b = 3 ∧ c = 7 := by
  have hba := invBound (show 0 < a by omega) hab
  have hcb := invBound (show 0 < b by omega) hbc
  have a2 : a = 2 := by
    by_contra he
    have h3 := invBound (by decide) (show 3 ≤ a by omega)
    have h4 : 4 ≤ c := by
      by_contra hc
      have e : a = 3 ∧ b = 3 ∧ c = 3 := by omega
      norm_num [e.1, e.2.1, e.2.2] at h
    have hc := invBound (by decide) h4
    norm_num at h3 hc
    linarith
  subst a
  norm_num at h hs
  have b3 : b = 3 := by
    by_contra h3
    by_cases h2 : b = 2
    · have hp : 0 < c := by omega
      norm_num [h2] at h
      linarith [show 0 < (c:ℚ)⁻¹ by positivity]
    by_cases h4 : b = 4
    · have c5 : 5 ≤ c := by
        by_contra hc
        have hce : c = 4 := by omega
        norm_num [h4, hce] at h
      have hc := invBound (by decide) c5
      norm_num [h4] at hc hs
      linarith
    have hb := invBound (by decide) (show 5 ≤ b by omega)
    norm_num at hb
    linarith
  subst b
  norm_num at h hs
  have c7 : c = 7 := by
    by_contra h7
    rcases (show c ≤ 6 ∨ 8 ≤ c by omega) with h6 | h8
    · have hc := invBound (show 0 < c by omega) h6
      norm_num at hc
      linarith
    · have hc := invBound (by decide) h8
      norm_num at hc
      linarith
  exact ⟨rfl, rfl, c7⟩

/-- Away from signature (0; 2,3,7), the general constant improves from 42 to 24. -/
theorem closedGap (g n : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < negOrbEuler g n ms) :
    1/24 ≤ negOrbEuler g n ms ∨
      (g = 0 ∧ n = 0 ∧ ms.Perm [2,3,7] ∧ negOrbEuler g n ms = 1/42) := by
  by_cases hs : 1/24 ≤ negOrbEuler g n ms
  · exact Or.inl hs
  right
  unfold negOrbEuler at hp hs ⊢
  by_cases large : 4 ≤ 4*g + 2*n + ms.length
  · have hb : (1:ℚ)/6 ≤ 2*g + (n:ℚ) - 2 + coneContrib ms := by
      rcases halfGap ms hm with he | he
      · have hh : 5 ≤ 4*g + 2*n + ms.length := by
          by_contra hn
          have e : 4*g + 2*n + ms.length = 4 := by omega
          have ec : 4*(g:ℚ) + 2*(n:ℚ) + (ms.length:ℚ) = 4 := by exact_mod_cast e
          linarith
        have hc : 5 ≤ 4*(g:ℚ) + 2*(n:ℚ) + (ms.length:ℚ) := by exact_mod_cast hh
        linarith
      · have hc : 4 ≤ 4*(g:ℚ) + 2*(n:ℚ) + (ms.length:ℚ) := by exact_mod_cast large
        linarith
    exact False.elim (hs (by linarith))
  have upper : coneContrib ms ≤ (ms.length : ℚ) := by
    clear hp hs large hm
    induction ms with
    | nil => simp [coneContrib]
    | cons m ms ih =>
      simp only [coneContrib, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith [show (0:ℚ) ≤ (m : ℚ)⁻¹ by positivity]
  have low : 2 < 2*g + n + ms.length := by
    have hc : (2:ℚ) < 2*(g:ℚ) + (n:ℚ) + (ms.length:ℚ) := by linarith
    exact_mod_cast hc
  have hg : g = 0 := by omega
  have hn : n = 0 := by omega
  have hl : ms.length = 3 := by omega
  subst g n
  refine ⟨rfl, rfl, ?_⟩
  let cmp := fun a b : ℕ => decide (a ≤ b)
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; omega) (by simp [cmp]; omega) ms
  have perm := List.mergeSort_perm ms cmp
  have hlen := perm.length_eq.trans hl
  have hmem : ∀ m ∈ ms.mergeSort cmp, 2 ≤ m := fun m h => hm m (perm.mem_iff.mp h)
  have heq : coneContrib (ms.mergeSort cmp) = coneContrib ms :=
    (perm.map (fun m : ℕ => (1:ℚ) - (m:ℚ)⁻¹)).sum_eq
  rw [← heq] at hp hs ⊢
  generalize ms.mergeSort cmp = xs at sorted hlen hmem hp hs perm ⊢
  match xs with
  | [a,b,c] =>
    simp [cmp] at sorted
    have ha := hmem a (by simp)
    simp [coneContrib] at hp hs
    obtain ⟨rfl, rfl, rfl⟩ := smallTriangle (c := c) (b := b) ha sorted.1.1 sorted.2
      (by linarith) (by linarith)
    exact ⟨perm.symm, by norm_num [coneContrib]⟩
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at hlen

/-- With a puncture, the next bound after 6 is 4. -/
theorem puncturedGap (g n : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < negOrbEuler g n ms) (hn : 1 ≤ n) :
    1/4 ≤ negOrbEuler g n ms ∨
      (g = 0 ∧ n = 1 ∧ ms.Perm [2,3] ∧ negOrbEuler g n ms = 1/6) := by
  by_cases hs : 1/4 ≤ negOrbEuler g n ms
  · exact Or.inl hs
  right
  unfold negOrbEuler at hp hs ⊢
  have large : 4*g + 2*n + ms.length ≤ 4 := by
    by_contra ht
    have hc : 5 ≤ 4*(g:ℚ) + 2*(n:ℚ) + (ms.length:ℚ) := by
      exact_mod_cast (show 5 ≤ 4*g + 2*n + ms.length by omega)
    rcases halfGap ms hm with h | h <;> linarith
  have hg : g = 0 := by omega
  subst g
  by_cases h2 : n = 2
  · have hl : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
    norm_num [h2, hl, coneContrib] at hp
  have hn1 : n = 1 := by omega
  subst n
  refine ⟨rfl, rfl, ?_⟩
  match ms with
  | [] => norm_num [coneContrib] at hp
  | [a] =>
    simp [coneContrib] at hp
    linarith [show (0:ℚ) ≤ (a:ℚ)⁻¹ by positivity]
  | [a,b] =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    simp [coneContrib] at hp hs
    have a3 : a ≤ 3 := by
      by_contra ht
      have h4 := invBound (by decide) (show 4 ≤ a by omega)
      have h2 := invBound (by decide) hb
      norm_num at h4 h2
      linarith
    have b3 : b ≤ 3 := by
      by_contra ht
      have h4 := invBound (by decide) (show 4 ≤ b by omega)
      have h2 := invBound (by decide) ha
      norm_num at h4 h2
      linarith
    rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
    · rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
      · norm_num at hp
      · exact ⟨List.Perm.refl _, by norm_num [coneContrib]⟩
    · rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
      · exact ⟨List.Perm.swap _ _ _, by norm_num [coneContrib]⟩
      · norm_num at hs
  | _ :: _ :: _ :: _ => simp at large; omega

private theorem orderBounds {g n N u v : ℕ} {ms : List ℕ} (h : 2 < 2*g + n)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hr : SatisfiesRH g n N u v ms) :
    (1/42 ≤ negOrbEuler u v ms ∧ N ≤ 42 * negEuler g n) ∧
    (1 ≤ v → 1/6 ≤ negOrbEuler u v ms ∧ N ≤ 6 * negEuler g n) := by
  unfold SatisfiesRH at hr
  have pos : (2:ℚ) < 2 * (g:ℚ) + (n:ℚ) := by exact_mod_cast h
  have hp : 0 < negOrbEuler u v ms := by
    by_contra! hle
    have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) N) hle
    linarith
  have hc : (negEuler g n : ℚ) = (N:ℚ) * negOrbEuler u v ms := by
    unfold negEuler
    rw [Nat.cast_sub h.le]
    push_cast
    exact hr
  have h42 : 1/42 ≤ negOrbEuler u v ms := by
    rcases closedGap u v ms hm hp with h24 | ⟨_, _, _, he⟩
    · linarith
    · exact he.ge
  have h6 (hv : 1 ≤ v) : 1/6 ≤ negOrbEuler u v ms := by
    rcases puncturedGap u v ms hm hp hv with h4 | ⟨_, _, _, he⟩
    · linarith
    · exact he.ge
  constructor
  · refine ⟨h42, ?_⟩
    have hq : (N:ℚ) ≤ 42 * (negEuler g n : ℚ) := by
      linarith [mul_le_mul_of_nonneg_left h42 (Nat.cast_nonneg (α := ℚ) N)]
    exact_mod_cast hq
  · intro hv
    refine ⟨h6 hv, ?_⟩
    have hq : (N:ℚ) ≤ 6 * (negEuler g n : ℚ) := by
      linarith [mul_le_mul_of_nonneg_left (h6 hv) (Nat.cast_nonneg (α := ℚ) N)]
    exact_mod_cast hq

/-- Replacing marked cone points by punctures contributes the orbit sizes upstairs. -/
private theorem orbitSum (N : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) :
    (((ds.map fun d => N / d).sum : ℕ) : ℚ) + (N:ℚ) * coneContrib ds =
      (N:ℚ) * ds.length := by
  induction ds with
  | nil => simp [coneContrib]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hd
    have nd : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hdiv : ((N / d : ℕ) : ℚ) = (N:ℚ) * (d:ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff nd]
      exact_mod_cast Nat.div_mul_cancel hd.1.2
    have e : coneContrib (d :: ds) = 1 - (d : ℚ)⁻¹ + coneContrib ds := by
      simp [coneContrib]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one, e, hdiv]
    linarith [ih hd.2]

theorem sharpBounds :
    (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n) ∧
    (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      1 ≤ n' →
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms ∧ N ≤ 6 * negEuler g n) ∧
    ((negOrbEuler 0 0 [2, 3, 7] = 1 / 42 ∧ SatisfiesRH 3 0 168 0 0 [2, 3, 7]) ∧
     (negOrbEuler 0 1 [2, 3] = 1 / 6 ∧
       SatisfiesRH 0 3 6 0 1 [2, 3] ∧
       SatisfiesRH 1 1 6 0 1 [2, 3]) ∧
     (∀ (g n N N_ext g' n' : ℕ) (ms : List ℕ),
       2 < 2 * g + n →
       (∀ m ∈ ms, 2 ≤ m) →
       SatisfiesRH g n N g' n' ms →
       N_ext ≤ 2 * N →
       N_ext ≤ 84 * negEuler g n) ∧
     42 * negEuler 3 0 < 2 * 168) ∧
    (∀ (g N g' : ℕ) (ms ds : List ℕ),
      (∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) →
      (SatisfiesRH g 0 N g' 0 (ms ++ ds) ↔
        SatisfiesRH g ((ds.map (fun d => N / d)).sum) N g' ds.length ms)) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g n N u v ms h hm hr
    exact (orderBounds h hm hr).1
  · intro g n N u v ms hv h hm hr
    exact (orderBounds h hm hr).2 hv
  · norm_num [negOrbEuler, coneContrib, SatisfiesRH]
  · norm_num [negOrbEuler, coneContrib, SatisfiesRH]
  · intro g n N E u v ms h hm hr hE
    have := (orderBounds h hm hr).1.2
    omega
  · decide
  · intro g N u ms ds hd
    have he : coneContrib (ms ++ ds) = coneContrib ms + coneContrib ds := by
      simp [coneContrib, List.sum_append]
    simp only [SatisfiesRH, negOrbEuler, he, Nat.cast_zero, add_zero]
    have ho := orbitSum N ds hd
    constructor <;> intro h <;> linarith

end Hurwitz
