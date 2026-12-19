import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
Directed rectangle duality. There are w horizontal steps and k rows.
A i j chooses the east direction on horizontal bond (i,j).
V i j opens the vertical bond from (i,j-1) to (i,j).
The two outside vertical sides have no effect on a crossing.
-/

namespace ArrowDual
open Finset
open scoped Classical

structure Grid where
  east : ℕ → ℕ → Prop
  vert : ℕ → ℕ → Prop

def Grid.dual (G : Grid) : Grid :=
  ⟨fun j i => ¬G.east i j, fun j i => ¬G.vert i j⟩

inductive Reached (G : Grid) (w k : ℕ) : ℕ → ℕ → Prop
  | start {y} : y < k → Reached G w k 0 y
  | right {x y} : Reached G w k x y → x < w → G.east x y → Reached G w k (x+1) y
  | left {x y} : Reached G w k (x+1) y → ¬G.east x y → Reached G w k x y
  | up {x y} : Reached G w k x y → 0 < x → x < w → y+1 < k →
      G.vert x (y+1) → Reached G w k x (y+1)
  | down {x y} : Reached G w k x (y+1) → 0 < x → x < w →
      G.vert x (y+1) → Reached G w k x y

def crosses (G : Grid) (w k : ℕ) : Prop := ∃ y, Reached G w k w y

variable {G : Grid} {w k x y : ℕ}

lemma Reached.inside (p : Reached G w k x y) : x ≤ w ∧ y < k := by
  induction p <;> omega

/-- An integer potential starting at zero and ending at one.
Every permitted step weakly decreases it. -/
structure Barrier (G : Grid) (w k : ℕ) (b : ℕ → ℕ → ℤ) : Prop where
  start : ∀ j, j < k → b 0 j = 0
  stop : ∀ j, j < k → b w j = 1
  east : ∀ i j, i < w → j < k → G.east i j → b (i+1) j ≤ b i j
  west : ∀ i j, i < w → j < k → ¬G.east i j → b i j ≤ b (i+1) j
  vertical : ∀ i j, 0 < i → i < w → j+1 < k → G.vert i (j+1) →
    b i j = b i (j+1)

theorem barrier_iff : (∃ b, Barrier G w k b) ↔ ¬crosses G w k := by
  constructor
  · rintro ⟨b,h⟩ ⟨y,p⟩
    have low {i j} (q : Reached G w k i j) : b i j ≤ 0 := by
      induction q with
      | start a => exact (h.start _ a).le
      | right q a e ih => exact le_trans (h.east _ _ a q.inside.2 e) ih
      | left q e ih =>
        exact le_trans (h.west _ _ (by have := q.inside; omega) q.inside.2 e) ih
      | up q u v z e ih => rwa [← h.vertical _ _ u v z e]
      | down q u v e ih => rwa [h.vertical _ _ u v q.inside.2 e]
    have := low p
    rw [h.stop y p.inside.2] at this
    omega
  · intro hn
    refine ⟨fun i j => if Reached G w k i j then 0 else 1, ?_⟩
    constructor
    · exact fun _ hj => if_pos (.start hj)
    · exact fun j _ => if_neg (fun p => hn ⟨j,p⟩)
    · intro i j hi _ e
      by_cases h : Reached G w k i j
      · simp [h,h.right hi e]
      · simp only [h, if_false]; split <;> omega
    · intro i j _ _ e
      by_cases h : Reached G w k (i+1) j
      · simp [h,h.left e]
      · simp only [h, if_false]; split <;> omega
    · intro i j u v z e
      have : Reached G w k i j ↔ Reached G w k i (j+1) :=
        ⟨fun p => p.up u v z e, fun p => p.down u v e⟩
      simp only [this]

/-- Integrate a walk across each vertical cut below height j. The
discrepancy on a closed vertical bond is the endpoint contribution. -/
private structure Flux (G : Grid) (w k x y : ℕ) (d : ℕ → ℕ → ℤ) : Prop where
  bottom : ∀ i, i < w → d 0 i = 0
  top : ∀ i, i < w → d k i = if i < x then 1 else 0
  rise : ∀ i j, i < w → j < k → G.east i j → d j i ≤ d (j+1) i
  fall : ∀ i j, i < w → j < k → ¬G.east i j → d (j+1) i ≤ d j i
  side : ∀ i j, 0 < i → i < w → 0 < j → j < k → ¬G.vert i j →
    d j (i-1) - d j i = if i = x ∧ y < j then 1 else 0

private theorem walk_flux (p : Reached G w k x y) : ∃ d, Flux G w k x y d := by
  induction p with
  | start h =>
    refine ⟨fun _ _ => 0, ?_⟩
    constructor <;> intros <;> (try split_ifs) <;> omega
  | @right x y p _ e ih =>
    obtain ⟨d,f⟩ := ih
    refine ⟨fun j i => d j i + if i = x ∧ y < j then 1 else 0, ?_⟩
    constructor
    · intro i hi; simp [f.bottom i hi]
    · intro i hi
      have := p.inside
      rw [f.top i hi]
      split_ifs <;> omega
    · intro i j u v a
      have := f.rise i j u v a
      split_ifs <;> omega
    · intro i j u v a
      have ne : ¬(i = x ∧ j = y) := by rintro ⟨rfl,rfl⟩; contradiction
      have := f.fall i j u v a
      split_ifs <;> omega
    · intro i j u v l r a
      have := f.side i j u v l r a
      split_ifs at * <;> omega
  | @left x y p e ih =>
    obtain ⟨d,f⟩ := ih
    refine ⟨fun j i => d j i - if i = x ∧ y < j then 1 else 0, ?_⟩
    constructor
    · intro i hi; simp [f.bottom i hi]
    · intro i hi
      have := p.inside
      rw [f.top i hi]
      split_ifs <;> omega
    · intro i j u v a
      have ne : ¬(i = x ∧ j = y) := by rintro ⟨rfl,rfl⟩; contradiction
      have := f.rise i j u v a
      split_ifs <;> omega
    · intro i j u v a
      have := f.fall i j u v a
      split_ifs <;> omega
    · intro i j u v l r a
      have := f.side i j u v l r a
      split_ifs at * <;> omega
  | @up x y p _ _ _ e ih =>
    obtain ⟨d,f⟩ := ih
    refine ⟨d, f.bottom, f.top, f.rise, f.fall, ?_⟩
    intro i j u v l r a
    have ne : ¬(i = x ∧ j = y+1) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [f.side i j u v l r a]
    split_ifs <;> omega
  | @down x y p _ _ e ih =>
    obtain ⟨d,f⟩ := ih
    refine ⟨d, f.bottom, f.top, f.rise, f.fall, ?_⟩
    intro i j u v l r a
    have ne : ¬(i = x ∧ j = y+1) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [f.side i j u v l r a]
    split_ifs <;> omega

theorem excludes (h : crosses G w k) : ¬crosses G.dual k w := by
  obtain ⟨y,p⟩ := h
  obtain ⟨d,f⟩ := walk_flux p
  apply barrier_iff.mp
  refine ⟨d,f.bottom,fun i hi => (f.top i hi).trans (if_pos hi),
    fun j i v u a => f.fall i j u v a,
    fun j i v u a => f.rise i j u v (not_not.mp a), ?_⟩
  intro j i u v z e
  have := f.side (i+1) j (by omega) z u v e
  rw [if_neg (by omega : ¬(i+1 = w ∧ y < j))] at this
  exact sub_eq_zero.mp this

/-- The pairing of horizontal jumps of b with d cannot increase in
a row. Between rows it is conserved by a telescoping sum. -/
private theorem incompatible {b d : ℕ → ℕ → ℤ}
    (a : Barrier G w k b) (c : Barrier G.dual k w d) (hk : 0 < k) : False := by
  let L := fun j l => ∑ i ∈ range w, (b (i+1) j - b i j) * d l i
  have monotone (j : ℕ) (v : j < k) : L j (j+1) ≤ L j j := by
    apply sum_le_sum
    intro i hi
    have u := mem_range.mp hi
    by_cases h : G.east i j
    · exact mul_le_mul_of_nonpos_left (c.west j i v u (not_not.mpr h))
        (sub_nonpos.mpr (a.east i j u v h))
    · exact mul_le_mul_of_nonneg_left (c.east j i v u h)
        (sub_nonneg.mpr (a.west i j u v h))
  have shift (j : ℕ) (v : j+1 < k) : L (j+1) (j+1) = L j (j+1) := by
    let B := fun i => (b i (j+1) - b i j) * d (j+1) (i-1)
    have hw : B w = 0 := by simp [B, a.stop _ v, a.stop _ (by omega : j < k)]
    have hz : B 0 = 0 := by simp [B, a.start _ v, a.start _ (by omega : j < k)]
    apply sub_eq_zero.mp
    unfold L
    rw [← sum_sub_distrib]
    refine Eq.trans ?_ ((sum_range_sub B w).trans (by rw [hw,hz,sub_self]))
    apply sum_congr rfl
    intro i hi
    have u := mem_range.mp hi
    have m : B i = (b i (j+1) - b i j) * d (j+1) i := by
      by_cases z : i = 0
      · subst i; rfl
      by_cases o : G.vert i (j+1)
      · simp [B,a.vertical _ _ (by omega) u v o]
      have r := c.vertical (j+1) (i-1) (by omega) v (by omega)
        (by change ¬G.vert (i-1+1) (j+1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)])
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at r
      exact congrArg ((b i (j+1) - b i j) * ·) r
    rw [m]
    simp only [B,Nat.add_sub_cancel]
    ring
  have bound (j : ℕ) (v : j < k) : L j (j+1) ≤ 0 := by
    induction j with
    | zero =>
      apply le_trans (monotone _ v)
      exact le_of_eq (sum_eq_zero fun i hi => by rw [c.start i (mem_range.mp hi),mul_zero])
    | succ j ih =>
      apply le_trans (monotone _ v)
      rw [shift j v]
      exact ih (by omega)
  have last : L (k-1) k = 1 := by
    unfold L
    refine Eq.trans ?_ ((sum_range_sub (fun i => b i (k-1)) w).trans ?_)
    · exact sum_congr rfl fun i hi => by rw [c.stop i (mem_range.mp hi),mul_one]
    · rw [a.stop _ (by omega),a.start _ (by omega),sub_zero]
  have z := bound (k-1) (by omega)
  rw [Nat.sub_add_cancel hk,last] at z
  omega

/-- Exactly one of the directed crossings exists, for every assignment. -/
theorem crossing_iff (G : Grid) (w k : ℕ) (hk : 0 < k) :
    crosses G w k ↔ ¬crosses G.dual k w := by
  refine ⟨excludes, fun hd => ?_⟩
  by_contra hp
  obtain ⟨b,a⟩ := barrier_iff.mpr hp
  obtain ⟨d,c⟩ := barrier_iff.mpr hd
  exact incompatible a c hk

/-- Both masks occupy the same w by k array. Unused vertical entries
with either coordinate zero are independent dummy bits. -/
abbrev Mask (w k : ℕ) := Finset (Fin w × Fin k)
abbrev Sample (w k : ℕ) := Mask w k × Mask w k

def board (hw : 0 < w) (hk : 0 < k) (s : Sample w k) : Grid :=
  let loc := fun i j => ((⟨i % w,Nat.mod_lt _ hw⟩ : Fin w), (⟨j % k,Nat.mod_lt _ hk⟩ : Fin k))
  ⟨fun i j => loc i j ∈ s.1, fun i j => loc i j ∈ s.2⟩

private def flipMask (w k : ℕ) : Mask w k ≃ Mask k w :=
  (Equiv.prodComm _ _).finsetCongr.trans
    ⟨fun t => tᶜ, fun t => tᶜ, fun _ => compl_compl _, fun _ => compl_compl _⟩

private def turn (w k : ℕ) : Sample w k ≃ Sample k w :=
  (flipMask w k).prodCongr (flipMask w k)

private lemma turned (hw : 0 < w) (hk : 0 < k) (s : Sample w k) :
    board hk hw (turn w k s) = (board hw hk s).dual := by
  simp only [board,Grid.dual]
  congr 1 <;> funext j i <;> apply propext <;>
    exact mem_compl.trans (not_congr mem_map_equiv)

private lemma rank_turn (s : Sample w k) :
    (turn w k s).1.card = w*k - s.1.card := by
  change ((s.1.map (Equiv.prodComm _ _).toEmbedding)ᶜ).card = _
  rw [card_compl,card_map,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]

noncomputable section

def successes (hw : 0 < w) (hk : 0 < k) (r : ℕ) : ℕ :=
  ∑ s : Sample w k, if s.1.card = r ∧ crosses (board hw hk s) w k then 1 else 0

def population (w k r : ℕ) : ℕ :=
  ∑ s : Sample w k, if s.1.card = r then 1 else 0

/-- At complementary ranks the two crossing counts sum to the full
number of samples of the given rank. -/
theorem rank_duality (hw : 0 < w) (hk : 0 < k) {r : ℕ} (hr : r ≤ w*k) :
    successes hw hk r + successes hk hw (w*k-r) = population w k r := by
  unfold successes population
  rw [← Equiv.sum_comp (turn w k), ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have hs : s.1.card ≤ w*k := by simpa using card_le_univ s.1
  have eq : w*k-s.1.card = w*k-r ↔ s.1.card = r := by omega
  have cc := crossing_iff (board hw hk s) w k hk
  by_cases a : s.1.card = r
  · by_cases b : crosses (board hw hk s).dual k w <;>
      simp only [turned hw hk,rank_turn,cc,a,b] <;> decide
  · simp [rank_turn, eq, a]

theorem half (hw : 0 < w) {r : ℕ} (hr : 2*r = w*w) :
    2 * successes hw hw r = population w w r := by
  have e := rank_duality hw hw (show r ≤ w*w by omega)
  rw [show w*w-r = r by omega] at e
  rwa [two_mul]

theorem population_eq (w k r : ℕ) :
    population w k r = (w*k).choose r * 2^(w*k) := by
  unfold population
  rw [← card_filter]
  have z : {s ∈ (univ : Finset (Sample w k)) | s.1.card = r} =
      (powersetCard r (univ : Mask w k)) ×ˢ (univ : Finset (Mask w k)) := by
    ext s
    simp [mem_powersetCard]
  rw [z,card_product,card_powersetCard]
  simp [Mask]

theorem counts (hw : 0 < w) (hk : 0 < k) {r : ℕ} (hr : r ≤ w*k) :
    successes hw hk r + successes hk hw (w*k-r) = (w*k).choose r * 2^(w*k) :=
  (rank_duality hw hk hr).trans (population_eq _ _ _)

/-- Sum of east-minus-west on successful boards before normalization. -/
def charge (w k : ℕ) (s : Sample w k) : ℤ := 2 * (s.1.card : ℤ) - (w:ℤ)*k

def moment (hw : 0 < w) (hk : 0 < k) : ℤ :=
  ∑ s : Sample w k, if crosses (board hw hk s) w k then charge w k s else 0

private lemma neg_turn (s : Sample w k) : charge k w (turn w k s) = -charge w k s := by
  have hs : s.1.card ≤ w*k := by simpa using card_le_univ s.1
  unfold charge
  rw [rank_turn,Nat.cast_sub hs,Nat.cast_mul]
  ring

private lemma balanced (w k : ℕ) : ∑ s : Sample w k, charge w k s = 0 := by
  let e : Sample w k ≃ Sample w k :=
    ⟨fun s => (s.1ᶜ,s.2), fun s => (s.1ᶜ,s.2),
      fun s => by simp, fun s => by simp⟩
  have ne (s : Sample w k) : charge w k (e s) = -charge w k s := by
    have hs : s.1.card ≤ w*k := by simpa using card_le_univ s.1
    change 2 * ((s.1ᶜ.card : ℕ) : ℤ) - (w:ℤ)*k = _
    rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_sub hs,Nat.cast_mul]
    unfold charge
    ring
  have u := Equiv.sum_comp e (charge w k)
  simp only [ne,sum_neg_distrib] at u
  omega

/-- Transposition preserves the unnormalized signed first moment. -/
theorem moment_duality (hw : 0 < w) (hk : 0 < k) : moment hw hk = moment hk hw := by
  unfold moment
  rw [← Equiv.sum_comp (turn w k)]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (balanced w k)
  apply sum_congr rfl
  intro s _
  have cc := crossing_iff (board hw hk s) w k hk
  by_cases b : crosses (board hw hk s).dual k w <;>
    simp [turned hw hk,neg_turn,cc,b]

end
end ArrowDual
