import Proofs.Percolation.Pins
import Proofs.Percolation.Rank

open Finset PercolationGrid EastPins
open scoped Classical
noncomputable section

namespace ArrowGrid
variable {w h : ℕ}

abbrev Bond (w h : ℕ) := Vertex w h × Vertex w h

def east (w h : ℕ) : Finset (Bond w h) :=
  (univ ×ˢ univ).filter (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)

def hit (R : Vertex w h → Vertex w h → Prop) : Prop :=
  ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧ Relation.ReflTransGen R l r

private def src (R : Vertex w h → Vertex w h → Prop) (u : Vertex w h) : Prop :=
  ∃ l : Vertex w h, l.1.val = 0 ∧ Relation.ReflTransGen R l u

private theorem src_mono {R S : Vertex w h → Vertex w h → Prop}
    (sub : R ≤ S) {u : Vertex w h} : src R u → src S u := by
  rintro ⟨l,hl,p⟩
  exact ⟨l,hl,Relation.ReflTransGen.mono sub _ _ p⟩

private theorem same_hit {R S : Vertex w h → Vertex w h → Prop}
    (sub : R ≤ S) (step : ∀ x y, src R x → S x y → src R y) :
    hit S ↔ hit R := by
  constructor
  · rintro ⟨l,r,hl,hr,p⟩
    have aux (x) (q : Relation.ReflTransGen S l x) : src R x := by
      induction q with
      | refl => exact ⟨l,hl,.refl⟩
      | tail _ e ih => exact step _ _ ih e
    obtain ⟨a,ha,t⟩ := aux r p
    exact ⟨a,r,ha,hr,t⟩
  · rintro ⟨l,r,hl,hr,p⟩
    exact ⟨l,r,hl,hr,Relation.ReflTransGen.mono sub _ _ p⟩

private theorem src_step {R : Vertex w h → Vertex w h → Prop}
    {x y : Vertex w h} (hx : src R x) (e : R x y) : src R y := by
  obtain ⟨l,hl,p⟩ := hx
  exact ⟨l,hl,p.tail e⟩

/-- At fixed values of all other bonds, summing over closed/open gives the
same result as summing over the two one-way choices. -/
theorem switching (R : Vertex w h → Vertex w h → Prop) (u v : Vertex w h) :
    let I := fun S : Vertex w h → Vertex w h → Prop => if hit S then (1:ℝ) else 0
    I R + I (fun x y => R x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) =
      I (fun x y => R x y ∨ (x=u ∧ y=v)) + I (fun x y => R x y ∨ (x=v ∧ y=u)) := by
  intro I
  let A := fun x y => R x y ∨ (x=u ∧ y=v)
  let B := fun x y => R x y ∨ (x=v ∧ y=u)
  let C := fun x y => R x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)
  have switchOne (x y : Vertex w h) (safe : src R y ∨ ¬src R x) :
      hit (fun a b => R a b ∨ (a=x ∧ b=y)) ↔ hit R := by
    refine same_hit (fun _ _ e => Or.inl e) ?_
    rintro a b ha (e | ⟨rfl,rfl⟩)
    · exact src_step ha e
    · exact safe.resolve_right (not_not.mpr ha)
  change I R + I C = I A + I B
  by_cases hu : src R u
  · have eq : hit C ↔ hit A := by
      refine same_hit (by unfold A C; intro x y; tauto) ?_
      rintro x y hx (e | e | ⟨rfl,rfl⟩)
      · exact src_step hx (Or.inl e)
      · exact src_step hx (Or.inr e)
      · exact src_mono (fun _ _ e => Or.inl e) hu
    have b : hit B ↔ hit R := switchOne v u (Or.inl hu)
    simp only [I,eq,b,add_comm]
  by_cases hv : src R v
  · have eq : hit C ↔ hit B := by
      refine same_hit (by unfold B C; intro x y; tauto) ?_
      rintro x y hx (e | ⟨rfl,rfl⟩ | e)
      · exact src_step hx (Or.inl e)
      · exact src_mono (fun _ _ e => Or.inl e) hv
      · exact src_step hx (Or.inr e)
    have a : hit A ↔ hit R := switchOne u v (Or.inr hu)
    simp only [I,eq,a]
  have eq : hit C ↔ hit R := by
    refine same_hit (fun _ _ e => Or.inl e) ?_
    rintro x y hx (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact src_step hx e
    · exact (hu hx).elim
    · exact (hv hx).elim
  have a : hit A ↔ hit R := switchOne u v (Or.inr hu)
  have b : hit B ↔ hit R := switchOne v u (Or.inr hv)
  simp only [I,eq,a,b]

def arcs (ω : Configuration w h) (A B : Finset (Bond w h)) (x y : Vertex w h) : Prop :=
  ((openGraph ω).Adj x y ∧ (y,x) ∉ A ∧ (x,y) ∉ B) ∨ (x,y) ∈ A ∨ (y,x) ∈ B

def mark (ω : Configuration w h) (A B : Finset (Bond w h)) : ℝ :=
  if hit (arcs ω A B) then 1 else 0

def count (A B : Finset (Bond w h)) : ℝ :=
  ∑ ω ∈ (grid w h).edgeFinset.powerset, mark ω A B

private theorem split_bond (E : Configuration w h) {e : Sym2 (Vertex w h)}
    (he : e ∈ E) (g : Configuration w h → ℝ) :
    (∑ ω ∈ E.powerset, g ω) =
      ∑ ω ∈ (E.erase e).powerset, (g ω + g (insert e ω)) := by
  have fresh (ω : Configuration w h) (hω : ω ∈ (E.erase e).powerset) : e ∉ ω :=
    fun hu => notMem_erase _ _ (mem_powerset.mp hω hu)
  have dis : Disjoint (E.erase e).powerset ((E.erase e).powerset.image (insert e)) := by
    refine disjoint_left.mpr ?_
    rintro ω hw h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact fresh _ hw (mem_insert_self _ _)
  have inj : Set.InjOn (insert e) (↑(E.erase e).powerset : Set (Configuration w h)) := by
    intro x hx y hy eq
    simpa only [erase_insert (fresh x hx),erase_insert (fresh y hy)] using
      congrArg (fun z : Configuration w h => z.erase e) eq
  have id := powerset_insert (E.erase e) e
  rw [insert_erase he] at id
  rw [id, sum_union dis, sum_image inj, sum_add_distrib]

set_option maxHeartbeats 600000 in
private theorem fresh_arcs (A B : Finset (Bond w h)) (u v : Vertex w h)
    (huv : u ≠ v) (ha : (u,v) ∉ A) (hb : (u,v) ∉ B)
    (ra : (v,u) ∉ A) (rb : (v,u) ∉ B)
    (ω : Configuration w h) (hω : s(u,v) ∉ ω) :
    let R := arcs ω A B
    let ω' := insert s(u,v) ω
    let A' := insert (u,v) A
    let B' := insert (u,v) B
    arcs ω' A B = (fun x y => R x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) ∧
    arcs ω A' B = (fun x y => R x y ∨ (x=u ∧ y=v)) ∧
    arcs ω A B' = (fun x y => R x y ∨ (x=v ∧ y=u)) ∧
    arcs ω' A' B = arcs ω A' B ∧ arcs ω' A B' = arcs ω A B' := by
  intro R ω' A' B'
  have hr : s(v,u) ∉ ω := by rw [Sym2.eq_swap]; exact hω
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext x y <;> apply propext <;>
    simp only [arcs, R, A', B', ω', openGraph, SimpleGraph.fromEdgeSet_adj, mem_coe,
      mem_insert, ne_eq, Sym2.eq_iff, Prod.mk.injEq] <;> grind

/-- Average over one unfixed bond using either of the two equivalent experiments. -/
theorem split_count (A B : Finset (Bond w h)) (ha : A ⊆ east w h) (hb : B ⊆ east w h)
    (e : Bond w h) (he : e ∈ east w h) (a : e ∉ A) (b : e ∉ B) :
    2 * count A B = count (insert e A) B + count A (insert e B) := by
  obtain ⟨u,v⟩ := e
  obtain ⟨adj,lt⟩ := (mem_filter.mp he).2
  have edge : s(u,v) ∈ (grid w h).edgeFinset := SimpleGraph.mem_edgeFinset.mpr adj
  have rev : (v,u) ∉ east w h := fun H => (not_lt.mpr lt.le) (mem_filter.mp H).2.2
  unfold count
  rw [split_bond _ edge, split_bond _ edge, split_bond _ edge, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω hω => ?_
  have hω' : s(u,v) ∉ ω := fun h => notMem_erase _ _ (mem_powerset.mp hω h)
  obtain ⟨ab,ax,by',aa,bb⟩ := fresh_arcs A B u v adj.ne a b
    (fun h => rev (ha h)) (fun h => rev (hb h)) ω hω'
  unfold mark
  rw [ab,aa,bb,ax,by']
  have s := switching (arcs ω A B) u v
  dsimp only at s
  rw [s]
  ring

end ArrowGrid

namespace PinLayers
variable {α : Type} [DecidableEq α]

def layer (E : Finset α) (j k : ℕ) : Finset (Finset α × Finset α) :=
  ((E.powersetCard j) ×ˢ (E.powersetCard k)).filter (fun p => Disjoint p.1 p.2)

def rest (E A B : Finset α) := E \ (A ∪ B)

lemma mem {E A B : Finset α} {j k : ℕ} :
    (A,B) ∈ layer E j k ↔ (A ⊆ E ∧ A.card = j) ∧ (B ⊆ E ∧ B.card = k) ∧ Disjoint A B := by
  simp only [layer,mem_filter,mem_product,mem_powersetCard,and_assoc]

lemma rest_mem {E A B : Finset α} {x : α} :
    x ∈ rest E A B ↔ x ∈ E ∧ x ∉ A ∧ x ∉ B := by
  simp [rest]

lemma rest_card {E A B : Finset α} {j k : ℕ} (p : (A,B) ∈ layer E j k) :
    (rest E A B).card = E.card - (j+k) := by
  obtain ⟨⟨a,u⟩,⟨b,v⟩,d⟩ := mem.mp p
  rw [rest,card_sdiff_of_subset (union_subset a b),card_union_of_disjoint d,u,v]

theorem sum_first (E : Finset α) (j k : ℕ) (g : Finset α → Finset α → ℝ) :
    (∑ p ∈ layer E j k, ∑ x ∈ rest E p.1 p.2, g (insert x p.1) p.2) =
      ((j:ℝ) + 1) * ∑ p ∈ layer E (j+1) k, g p.1 p.2 := by
  have rep (p : Finset α × Finset α) (hp : p ∈ layer E (j+1) k) :
      ((j:ℝ)+1) * g p.1 p.2 = ∑ _ ∈ p.1, g p.1 p.2 := by
    obtain ⟨a,b⟩ := p
    have q := (mem.mp hp).1.2
    simp [q]
  rw [mul_sum, sum_congr rfl rep, sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨(insert p.2 p.1.1,p.1.2),p.2⟩)
    (fun p _ => ⟨(p.1.1.erase p.2,p.1.2),p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨A,B⟩,x⟩ h
    obtain ⟨hp,hx⟩ := mem_sigma.mp h
    obtain ⟨⟨a,u⟩,v,d⟩ := mem.mp hp
    obtain ⟨ex,na,nb⟩ := rest_mem.mp hx
    exact mem_sigma.mpr ⟨mem.mpr ⟨⟨insert_subset ex a,(card_insert_of_notMem na).trans
      (congrArg (· + 1) u)⟩,v,disjoint_insert_left.mpr ⟨nb,d⟩⟩,mem_insert_self _ _⟩
  · rintro ⟨⟨A,B⟩,x⟩ h
    obtain ⟨hp,hx⟩ := mem_sigma.mp h
    obtain ⟨⟨a,u⟩,v,d⟩ := mem.mp hp
    change x ∈ A at hx
    exact mem_sigma.mpr ⟨mem.mpr ⟨⟨(erase_subset x A).trans a,by rw [card_erase_of_mem hx,u]; omega⟩,
      v,Disjoint.mono_left (erase_subset _ _) d⟩,rest_mem.mpr ⟨a hx,notMem_erase _ _,
        disjoint_left.mp d hx⟩⟩
  · rintro ⟨⟨A,B⟩,x⟩ h
    have hx : x ∉ A := (rest_mem.mp (mem_sigma.mp h).2).2.1
    simp [erase_insert hx]
  · rintro ⟨⟨A,B⟩,x⟩ h
    have hx : x ∈ A := (mem_sigma.mp h).2
    simp [insert_erase hx]
  · intro p _
    rfl

lemma swap_sum (E : Finset α) (j k : ℕ) (g : Finset α → Finset α → ℝ) :
    (∑ p ∈ layer E j k, g p.1 p.2) = ∑ p ∈ layer E k j, g p.2 p.1 := by
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    rintro ⟨A,B⟩ h
    obtain ⟨a,b,d⟩ := mem.mp h
    exact mem.mpr ⟨b,a,d.symm⟩

theorem sum_second (E : Finset α) (j k : ℕ) (g : Finset α → Finset α → ℝ) :
    (∑ p ∈ layer E j k, ∑ x ∈ rest E p.1 p.2, g p.1 (insert x p.2)) =
      ((k:ℝ) + 1) * ∑ p ∈ layer E j (k+1), g p.1 p.2 := by
  rw [swap_sum E j k (fun A B => ∑ x ∈ rest E A B, g A (insert x B)), swap_sum E j (k+1) g]
  refine Eq.trans ?_ (sum_first E k j (fun A B => g B A))
  exact sum_congr rfl fun p _ => by rw [show rest E p.2 p.1 = rest E p.1 p.2 by
    unfold rest; rw [union_comm]]

def mean (E : Finset α) (g : Finset α → Finset α → ℝ) (j k : ℕ) :=
  (∑ p ∈ layer E j k, g p.1 p.2) / ((layer E j k).card : ℝ)

/-- Double count a marked free bond, either before or after fixing it.
There are j+1 inverse choices on the first side, k+1 on the second. -/
theorem recurse (E : Finset α) (g : Finset α → Finset α → ℝ)
    (balance : ∀ A B, A ⊆ E → B ⊆ E → ∀ e ∈ E, e ∉ A → e ∉ B →
      2*g A B = g (insert e A) B + g A (insert e B))
    (j k : ℕ) (h : j+k < E.card) :
    mean E g j k = (mean E g (j+1) k + mean E g j (k+1)) / 2 := by
  let d : ℝ := ((E.card - (j+k) : ℕ) : ℝ)
  have pd : 0 < d := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  have countA := sum_first E j k (fun _ _ => 1)
  have countB := sum_second E j k (fun _ _ => 1)
  have eval (p : Finset α × Finset α) (hp : p ∈ layer E j k) :
      ∑ _ ∈ rest E p.1 p.2, (1 : ℝ) = d := by
    obtain ⟨A,B⟩ := p
    simp [d,rest_card hp]
  rw [sum_congr rfl eval] at countA countB
  simp only [sum_const,nsmul_eq_mul,mul_one] at countA countB
  have eq : d * (2 * ∑ p ∈ layer E j k, g p.1 p.2) =
      (j+1:ℝ) * (∑ p ∈ layer E (j+1) k, g p.1 p.2) +
      (k+1:ℝ) * (∑ p ∈ layer E j (k+1), g p.1 p.2) := by
    rw [← sum_first E j k g, ← sum_second E j k g, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl ?_
    rintro ⟨A,B⟩ hp
    obtain ⟨a,b,_⟩ := mem.mp hp
    rw [← eval (A,B) hp,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ex,na,nb⟩ := rest_mem.mp hx
    rw [one_mul]
    exact balance A B a.1 b.1 x ex na nb
  unfold mean
  have pj : (j:ℝ)+1 ≠ 0 := by positivity
  have pk : (k:ℝ)+1 ≠ 0 := by positivity
  rw [← mul_div_mul_left _ ((layer E (j+1) k).card : ℝ) pj,
      ← mul_div_mul_left _ ((layer E j (k+1)).card : ℝ) pk, ← countA, ← countB,
      ← add_div, ← eq, mul_comm _ d]
  rw [mul_div_mul_left _ _ pd.ne', mul_div_assoc]
  ring

lemma axis (E : Finset α) (g : Finset α → Finset α → ℝ) (j : ℕ) :
    mean E g j 0 = (∑ A ∈ E.powersetCard j, g A ∅) / ((E.powersetCard j).card : ℝ) := by
  have h : layer E j 0 = E.powersetCard j ×ˢ ({∅} : Finset (Finset α)) := by
    ext ⟨A,B⟩
    simp only [mem,mem_product,mem_powersetCard,mem_singleton,card_eq_zero]
    by_cases b : B = ∅ <;> simp [b]
  simp [mean,h]

end PinLayers

namespace ArrowGrid

def base (w h : ℕ) : ℝ := ((grid w h).edgeFinset.powerset.filter Crosses).card

/-- Average crossing probability relative to the ordinary one, given
j uniform east pins and k uniform west pins at disjoint positions. -/
def mixed (w h j k : ℕ) : ℝ :=
  PinLayers.mean (east w h) count j k / base w h

/-- All horizontal edges are oriented, with r of them east and the rest west.
The sequence is extended by the last value beyond the end. -/
def rank (w h r : ℕ) : ℝ := mixed w h (min r (volume w h)) (volume w h - r)

theorem mixed_step (w h j k : ℕ) (hk : j + k < volume w h) :
    mixed w h j k = (mixed w h (j+1) k + mixed w h j (k+1)) / 2 := by
  unfold mixed
  rw [PinLayers.recurse (east w h) count split_count j k hk]
  ring

theorem mixed_zero (w h j : ℕ) : mixed w h j 0 = boost w h j := by
  rw [mixed,PinLayers.axis,div_div]
  unfold boost
  have a (ω : Configuration w h) (A : Finset (Bond w h)) :
      arcs ω A ∅ = fun x y => ((openGraph ω).Adj x y ∧ (y,x) ∉ A) ∨ (x,y) ∈ A := by
    funext x y
    simp [arcs]
  have c (A : Finset (Bond w h)) :
      count A ∅ = (((grid w h).edgeFinset.powerset.filter fun ω =>
        hit (arcs ω A ∅)).card : ℝ) := by
    unfold count mark
    rw [sum_boole]
  simp only [base, east, c, a, hit]

theorem rank_nonneg (w h r : ℕ) : 0 ≤ rank w h r := by
  unfold rank mixed PinLayers.mean base count
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    by unfold mark; split <;> simp) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem base_pos (w h : ℕ) : 0 < base w h := by
  let V := (grid w h).edgeFinset
  let p := fun (i : ℕ) (u : i ≤ w) => ((⟨i, by omega⟩,0) : Vertex w h)
  have line (i : ℕ) (u : i ≤ w) :
      (openGraph V).Reachable (p 0 (Nat.zero_le _)) (p i u) := by
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      have q : i ≤ w := by omega
      have a : (grid w h).Adj (p i q) (p (i+1) u) := by
        change Nat.dist i (i+1) + Nat.dist 0 0 = 1
        unfold Nat.dist
        omega
      have edge : (openGraph V).Adj (p i q) (p (i+1) u) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr a,a.ne⟩
      exact (ih q).trans edge.reachable
  have ok : Crosses V := ⟨p 0 (Nat.zero_le _),p w le_rfl,rfl,rfl,line w le_rfl⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨V,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),ok⟩⟩)

theorem no_pins (w h : ℕ) : mixed w h 0 0 = 1 := by
  have eq (ω : Configuration w h) :
      hit (arcs ω ∅ ∅) ↔ Crosses ω := by
    have q : arcs ω ∅ ∅ = (openGraph ω).Adj := by funext x y; simp [arcs]
    simp only [hit,q,Crosses,SimpleGraph.reachable_iff_reflTransGen]
  have C : count (∅ : Finset (Bond w h)) ∅ = base w h := by
    simp only [count,base,mark,eq,sum_boole]
  rw [mixed,PinLayers.axis]
  simp [C,(base_pos w h).ne']

open RankPin

theorem mixed_eq (w h s j : ℕ) (valid : j + s ≤ volume w h) :
    mixed w h j (volume w h - j - s) = smooth (rank w h) s j := by
  induction s generalizing j with
  | zero =>
    simp only [rank, Nat.sub_zero, smooth, min_eq_left (show j ≤ volume w h by omega)]
  | succ s ih =>
    rw [mixed_step w h j (volume w h - j - (s+1)) (by omega)]
    have f : volume w h - j - (s+1) = volume w h - (j+1) - s := by omega
    have g : volume w h - j - (s+1) + 1 = volume w h - j - s := by omega
    rw [g, f, ih (j+1) (by omega), ih j (by omega)]
    simp only [smooth,avg,add_comm]

/-- Exact triangular transform, with no shape or size hypothesis. -/
theorem transform (w h k : ℕ) (hk : k ≤ volume w h) :
    boost w h k = smooth (rank w h) (volume w h - k) k := by
  rw [← mixed_eq w h _ k (by omega), Nat.sub_self, mixed_zero]

theorem center (w h : ℕ) : smooth (rank w h) (volume w h) 0 = 1 := by
  have t := transform w h 0 (Nat.zero_le _)
  rw [Nat.sub_zero, ← mixed_zero, no_pins] at t
  exact t.symm

theorem submulti {w h : ℕ} (mono : Monotone (rank w h)) (lc : LC (rank w h))
    (i j : ℕ) (hij : i+j ≤ volume w h) :
    boost w h (i+j) ≤ boost w h i * boost w h j := by
  have mid : P (rank w h) (volume w h) 0 = 1 := by simp [P,center]
  have s := sufficient (rank_nonneg w h) mono lc (volume w h)
    (by rw [mid]; exact zero_lt_one) i j hij
  rw [mid,div_one,div_one,div_one] at s
  rw [transform w h _ hij,transform w h i (by omega),transform w h j (by omega)]
  exact s

end ArrowGrid
end
