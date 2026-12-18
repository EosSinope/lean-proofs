import Proofs.Percolation.Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A two-unit flow certificate for the horizontal score. -/

namespace CutFlow
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

def exits (C : V → Prop) (x y : V) : Prop := C x ∧ ¬ C y

def flux (f : V → V → ℤ) (C : V → Prop) : ℤ :=
  ∑ x, ∑ y, if exits C x y then f x y else 0

def bit (C : V → Prop) (x : V) : ℤ := if C x then 1 else 0

def inc (u v x y : V) : ℤ := if x = u ∧ y = v then 1 else 0

theorem single (C : V → Prop) (u v : V) :
    flux (inc u v) C = if exits C u v then 1 else 0 := by
  unfold flux inc
  simp_rw [← ite_and, and_left_comm (a := exits C _ _)]
  simp [ite_and]
  rw [sum_eq_single v]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem flux_add (f g : V → V → ℤ) (C : V → Prop) :
    flux (fun x y => f x y + g x y) C = flux f C + flux g C := by
  simp only [flux, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp

theorem flux_sub (f g : V → V → ℤ) (C : V → Prop) :
    flux (fun x y => f x y - g x y) C = flux f C - flux g C := by
  simp only [flux, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp

structure UnitFlow (R : V → V → Prop) (s t : V) (f : V → V → ℤ) : Prop where
  skew : ∀ x y, f x y = -f y x
  cap : ∀ x y, f x y ≤ 1
  support : ∀ x y, 0 < f x y → R x y
  balance : ∀ C, flux f C = bit C s - bit C t

/-- Stop on the first visit to an arbitrary target set. This lets the
induction add a final step whose tail carries no previous outgoing flow. -/
theorem first_hit {R : V → V → Prop} {s t : V} (p : Relation.ReflTransGen R s t)
    (T : V → Prop) (ht : T t) :
    ∃ r, T r ∧ ∃ f, UnitFlow R s r f ∧ (∀ x y, T x → f x y ≤ 0) := by
  induction p generalizing T with
  | refl =>
    exact ⟨_, ht, fun _ _ => 0,
      ⟨by simp, by simp, by simp, by simp [flux]⟩, by simp⟩
  | @tail a b _ hab ih =>
    by_cases ha : T a
    · exact ih T ha
    obtain ⟨r, hr, f, hf, stop⟩ :=
      ih (fun x => T x ∨ x = a) (Or.inr rfl)
    rcases hr with hr | eq
    · exact ⟨r, hr, f, hf, fun x y h => stop x y (.inl h)⟩
    subst r
    refine ⟨b, ht, fun x y => f x y + inc a b x y - inc b a x y, ⟨?_,?_,?_,?_⟩, ?_⟩
    · intro x y
      have h := hf.skew x y
      unfold inc
      split_ifs <;> grind
    · intro x y
      have h := hf.cap x y
      have hx : x = a → f x y ≤ 0 := fun q => stop x y (.inr q)
      unfold inc
      split_ifs <;> grind
    · intro x y pos
      by_cases he : x = a ∧ y = b
      · obtain ⟨rfl,rfl⟩ := he
        exact hab
      · apply hf.support
        simp only [inc, if_neg he] at pos
        split at pos <;> omega
    · intro C
      rw [flux_sub, flux_add, hf.balance, single, single]
      unfold bit exits
      by_cases xa : C a <;> by_cases xb : C b <;> simp [xa,xb]
    · intro x y hx
      have h := stop x y (.inl hx)
      have ne : ¬ (x = a ∧ y = b) := fun he => ha (he.1 ▸ hx)
      simp only [inc, if_neg ne]
      split <;> omega

variable {L T : V → Prop}

def Separates (L T C : V → Prop) : Prop :=
  (∀ x, L x → C x) ∧ (∀ x, T x → ¬ C x)

def Available (G : V → V → Prop) (L T : V → Prop) : Prop :=
  ∃ x y, L x ∧ T y ∧ Relation.ReflTransGen G x y

def Forced (G : V → V → Prop) (L T : V → Prop) (x y : V) : Prop :=
  ∃ C, Separates L T C ∧ ∀ u v, (exits C u v ∧ G u v) ↔ (u = x ∧ v = y)

structure Route (G : V → V → Prop) (L T : V → Prop) (f : V → V → ℤ) : Prop where
  skew : ∀ x y, f x y = -f y x
  cap : ∀ x y, f x y ≤ 1
  support : ∀ x y, 0 < f x y → G x y
  balance : ∀ C, Separates L T C → flux f C = 1

variable {G : V → V → Prop} {f g : V → V → ℤ}

theorem one_route (p : Available G L T) : ∃ f, Route G L T f := by
  obtain ⟨l,r,hl,hr,q⟩ := p
  obtain ⟨y,hy,f,hf,_⟩ := first_hit q T hr
  refine ⟨f, hf.skew, hf.cap, hf.support, fun C h => ?_⟩
  rw [hf.balance]
  simp [bit,h.1 l hl,h.2 y hy]

theorem forced_value (hg : ∀ u v, G u v → G v u) (hf : Route G L T f)
    {x y : V} (hp : Forced G L T x y) : f x y = 1 := by
  obtain ⟨C, sep, only⟩ := hp
  have act (u v : V) (ne : f u v ≠ 0) : G u v := by
    rcases lt_or_gt_of_ne ne with a | b
    · exact hg v u (hf.support v u (by have := hf.skew u v; omega))
    · exact hf.support u v b
  rw [← hf.balance C sep]
  unfold flux
  rw [sum_eq_single x]
  · rw [sum_eq_single y]
    · exact (if_pos ((only x y).mpr ⟨rfl,rfl⟩).1).symm
    · intro v _ hv
      split
      · rename_i e; by_contra nf; exact hv ((only x v).mp ⟨e,act _ _ nf⟩).2
      · rfl
    · simp
  · intro u _ hu
    apply sum_eq_zero
    intro v _
    split
    · rename_i e; by_contra nf; exact hu ((only u v).mp ⟨e,act _ _ nf⟩).1
    · rfl
  · simp

/-- If the residual relation admits no crossing, the reached set has
exactly one outgoing edge. Such an edge is allowed a second traversal. -/
theorem residual (hg : ∀ u v, G u v → G v u) (hf : Route G L T f) :
    Available (fun u v => G u v ∧ (f u v ≤ 0 ∨ Forced G L T u v)) L T := by
  let R := fun u v => G u v ∧ (f u v ≤ 0 ∨ Forced G L T u v)
  let C := fun v => ∃ u, L u ∧ Relation.ReflTransGen R u v
  by_contra hn
  have sep : Separates L T C := by
    refine ⟨fun x hx => ⟨x,hx,.refl⟩, ?_⟩
    rintro y hy ⟨x,hx,p⟩
    exact hn ⟨x,y,hx,hy,p⟩
  have blocked (u v : V) (e : exits C u v) (a : G u v) :
      f u v = 1 ∧ ¬ Forced G L T u v := by
    have nr : ¬ R u v := by
      intro r
      obtain ⟨z,hz,p⟩ := e.1
      exact e.2 ⟨z,hz,p.tail r⟩
    have pos : 0 < f u v := lt_of_not_ge (fun h => nr ⟨a,.inl h⟩)
    exact ⟨by have := hf.cap u v; omega, fun h => nr ⟨a,.inr h⟩⟩
  let S := (univ ×ˢ univ).filter fun z : V × V => exits C z.1 z.2 ∧ G z.1 z.2
  have size : (S.card : ℤ) = 1 := by
    rw [← hf.balance C sep]
    have hcard : (↑S.card : ℤ) = ∑ _ ∈ S, (1 : ℤ) := by simp
    rw [hcard]
    unfold S flux
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases e : exits C u v
    · by_cases a : G u v
      · simp [e,a,(blocked u v e a).1]
      · have val : f u v = 0 := by
          have h1 := hf.skew u v
          have h2 : ¬ 0 < f u v := fun h => a (hf.support _ _ h)
          have h3 : ¬ 0 < f v u := fun h => a (hg _ _ (hf.support _ _ h))
          omega
        simp [e,a,val]
    · simp [e]
  obtain ⟨⟨x,y⟩,singleton⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have he (u v : V) : (exits C u v ∧ G u v) ↔ (u = x ∧ v = y) := by
    have eq : (u,v) ∈ S ↔ (u,v) ∈ ({(x,y)} : Finset (V × V)) := by rw [singleton]
    simpa [S] using eq
  have edge := (he x y).mpr ⟨rfl,rfl⟩
  exact (blocked _ _ edge.1 edge.2).2 ⟨C,sep,he⟩

/-- The extra unit of capacity is used precisely on indispensable bonds. -/
theorem two_units (hg : ∀ u v, G u v → G v u) (p : Available G L T) :
    ∃ F : V → V → ℤ,
      (∀ x y, F x y = - F y x) ∧
      (∀ x y, F x y ≤ 2) ∧
      (∀ x y, 0 < F x y → G x y) ∧
      (∀ x y, F x y = 2 ↔ Forced G L T x y) ∧
      (∀ C, Separates L T C → flux F C = 2) := by
  obtain ⟨f,hf⟩ := one_route p
  obtain ⟨g,hg'⟩ := one_route (residual hg hf)
  have gr : Route G L T g :=
    ⟨hg'.skew,hg'.cap,fun x y h => (hg'.support x y h).1,hg'.balance⟩
  refine ⟨fun x y => f x y + g x y, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    have := hf.skew x y
    have := gr.skew x y
    omega
  · intro x y
    dsimp only
    have := hf.cap x y
    have := gr.cap x y
    omega
  · intro x y h
    dsimp only at h
    by_cases h' : 0 < f x y
    · exact hf.support _ _ h'
    · exact gr.support _ _ (by omega)
  · intro x y
    dsimp only
    constructor
    · intro sat
      have := hf.cap x y
      have := gr.cap x y
      exact (hg'.support x y (by omega)).2.resolve_left (by omega)
    · intro hp
      rw [forced_value hg hf hp, forced_value hg gr hp]
      rfl
  · intro C sep
    rw [flux_add,hf.balance C sep,gr.balance C sep]
    rfl

end
end CutFlow

namespace PercolationExtrema
open PercolationGrid CutFlow Finset
open scoped Classical
noncomputable section
variable {w h : ℕ}

def leftSide (v : Vertex w h) : Prop := v.1.val = 0
def rightSide (v : Vertex w h) : Prop := v.1.val = w

theorem crossing_path (ω : Configuration w h) :
    Crosses ω ↔ Available (openGraph ω).Adj leftSide rightSide := by
  simp only [Crosses,Available,leftSide,rightSide,SimpleGraph.reachable_iff_reflTransGen]

def reachableLeft (ω : Configuration w h) (v : Vertex w h) : Prop :=
  ∃ l, leftSide l ∧ (openGraph ω).Reachable l v

theorem op_forced {ω : Configuration w h} {u v : Vertex w h} (hp : OrientedPivotal ω u v) :
    Forced (openGraph ω).Adj leftSide rightSide u v := by
  obtain ⟨he,nc,⟨l,hl,lu⟩,r,hr,vr⟩ := hp
  let C := reachableLeft (ω.erase s(u,v))
  have cu : C u := ⟨l,hl,lu⟩
  have nv : ¬ C v := by
    rintro ⟨a,ha,av⟩
    exact nc ⟨a,r,ha,hr,av.trans vr⟩
  have ne : u ≠ v := fun eq => nv (eq ▸ cu)
  refine ⟨C,⟨fun x hx => ⟨x,hx,.rfl⟩, ?_⟩,?_⟩
  · rintro y hy ⟨a,ha,ay⟩
    exact nc ⟨a,y,ha,hy,ay⟩
  intro x y
  constructor
  · rintro ⟨⟨⟨a,ha,ax⟩,ny⟩,xy⟩
    have eq : s(x,y) = s(u,v) := by
      by_contra neq
      have keep : (openGraph (ω.erase s(u,v))).Adj x y :=
        (SimpleGraph.fromEdgeSet_adj _).mpr
          ⟨mem_erase.mpr ⟨neq, ((SimpleGraph.fromEdgeSet_adj _).mp xy).1⟩, xy.ne⟩
      exact ny ⟨a,ha,ax.trans keep.reachable⟩
    rcases Sym2.eq_iff.mp eq with hxy | ⟨xu,yv⟩
    · exact hxy
    · exact False.elim (ny (yv.symm ▸ cu))
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨cu,nv⟩,(SimpleGraph.fromEdgeSet_adj _).mpr ⟨he,ne⟩⟩


lemma prefix_before_exit {ω : Configuration w h} {u v l r : Vertex w h}
    (C : Vertex w h → Prop) (hl : C l) (hr : ¬ C r)
    (only : ∀ a b, (exits C a b ∧ (openGraph ω).Adj a b) ↔ (a = u ∧ b = v))
    (p : (openGraph ω).Reachable l r) :
    (openGraph (ω.erase s(u,v))).Reachable l u := by
  have e := ((only u v).mpr ⟨rfl,rfl⟩).1
  let Y := openGraph (ω.erase s(u,v))
  by_contra hn
  apply hr
  suffices C r ∧ Y.Reachable l r from this.1
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  clear hr
  induction p with
  | refl => exact ⟨hl,.rfl⟩
  | @tail a b _ ab ih =>
    have na : a ≠ u := fun h => hn ((congrArg (Y.Reachable l) h).mp ih.2)
    have cb : C b := by
      by_contra nb
      exact na ((only a b).mp ⟨⟨ih.1,nb⟩,ab⟩).1
    have ne : s(a,b) ≠ s(u,v) := by
      intro h
      rcases Sym2.eq_iff.mp h with h | h
      · exact na h.1
      · exact e.2 (h.1 ▸ ih.1)
    have y : Y.Adj a b := (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨mem_erase.mpr ⟨ne,((SimpleGraph.fromEdgeSet_adj _).mp ab).1⟩,ab.ne⟩
    exact ⟨cb,ih.2.trans y.reachable⟩

theorem forced_op {ω : Configuration w h} {u v : Vertex w h} (cross : Crosses ω)
    (hp : Forced (openGraph ω).Adj leftSide rightSide u v) : OrientedPivotal ω u v := by
  obtain ⟨C, sep, only⟩ := hp
  obtain ⟨l,r,hl,hr,p⟩ := cross
  have cl := sep.1 l hl
  have nr := sep.2 r hr
  have lu := prefix_before_exit C cl nr only p
  have vr := prefix_before_exit (ω := ω) (u := v) (v := u) (fun x => ¬ C x)
    nr (not_not.mpr cl) (by
      intro a b
      have q := only b a
      simp only [exits,not_not] at q ⊢
      rw [and_comm (a := ¬ C a),SimpleGraph.adj_comm, q, and_comm]) p.symm
  rw [Sym2.eq_swap] at vr
  refine ⟨((SimpleGraph.fromEdgeSet_adj _).mp ((only u v).mpr ⟨rfl,rfl⟩).2).1,
      ?_,⟨l,hl,lu⟩,r,hr,vr.symm⟩
  rintro ⟨a,b,ha,hb,q⟩
  apply sep.2 b hb
  rw [SimpleGraph.reachable_iff_reflTransGen] at q
  clear hb
  induction q with
  | refl => exact sep.1 _ ha
  | @tail x y _ xy ih =>
    by_contra ny
    obtain ⟨hxy,ne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp xy
    obtain ⟨notedge,mem⟩ := mem_erase.mp hxy
    have prev : (openGraph ω).Adj x y := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem,ne⟩
    exact notedge (Sym2.eq_iff.mpr (.inl ((only x y).mp ⟨⟨ih,ny⟩,prev⟩)))


def col (i : Fin w) (u : Vertex w h) : Prop := u.1.val ≤ i.val

lemma col_sep (i : Fin w) : Separates leftSide rightSide (col (h := h) i) := by
  unfold Separates leftSide rightSide col
  constructor <;> intro u hu <;> omega

theorem col_flux {f : Vertex w h → Vertex w h → ℤ}
    (supp : ∀ x y, f x y ≠ 0 → (grid w h).Adj x y) (i : Fin w) :
    flux f (col i) = ∑ j : Fin (h+1), f (i.castSucc,j) (i.succ,j) := by
  have eq (x y : Vertex w h) :
      (if exits (col i) x y then f x y else 0) =
      if x.1 = i.castSucc then (if y = (i.succ,x.2) then f x y else 0) else 0 := by
    by_cases hz : f x y = 0
    · simp [hz]
    have adj := supp x y hz
    change Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1 at adj
    unfold Nat.dist at adj
    simp only [exits,col,Prod.ext_iff,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> first | rfl | omega
  unfold flux
  simp_rw [eq]
  rw [← Finset.univ_product_univ, sum_product]
  rw [sum_eq_single i.castSucc]
  · simp
  · intro j _ hj; simp [hj]
  · simp

def score (ω : Configuration w h) (u v : Vertex w h) : ℤ :=
  (if OrientedPivotal ω u v then 1 else 0) -
    (if OrientedPivotal ω v u then 1 else 0)

def columnScore (ω : Configuration w h) (i : Fin w) : ℤ :=
  ∑ j : Fin (h+1), score ω (i.castSucc,j) (i.succ,j)

/-- Each unit of horizontal displacement has net flux two. On one bond the
difference between three times the local signed pivotal contribution and
the flux has absolute value at most one. Sum over the height of the cut. -/
theorem column_bounds {ω : Configuration w h} (valid : ω ⊆ (grid w h).edgeFinset)
    (cross : Crosses ω) (i : Fin w) :
    1 - (h : ℤ) ≤ 3 * columnScore ω i ∧ 3 * columnScore ω i ≤ (h : ℤ) + 3 := by
  obtain ⟨f,sk,cap,supp,sat,bal⟩ :=
    two_units (fun _ _ h => h.symm) ((crossing_path ω).mp cross)
  have fgrid (x y : Vertex w h) (ne : f x y ≠ 0) : (grid w h).Adj x y := by
    have edge : (openGraph ω).Adj x y := by
      rcases lt_or_gt_of_ne ne with a | b
      · exact (supp y x (by have := sk x y; omega)).symm
      · exact supp _ _ b
    exact SimpleGraph.mem_edgeFinset.mp (valid ((SimpleGraph.fromEdgeSet_adj _).mp edge).1)
  have cut := bal (col i) (col_sep i)
  rw [col_flux fgrid] at cut
  have bound (u v : Vertex w h) : f u v - 1 ≤ 3 * score ω u v ∧
      3 * score ω u v ≤ f u v + 1 := by
    have sat' (x y : Vertex w h) : OrientedPivotal ω x y ↔ f x y = 2 :=
      ⟨fun hp => (sat _ _).mpr (op_forced hp),fun he => forced_op cross ((sat _ _).mp he)⟩
    have h1 := cap u v
    have h2 := cap v u
    have h3 := sk u v
    simp only [score,sat']
    split_ifs <;> omega
  unfold columnScore
  rw [Finset.mul_sum]
  have low := Finset.sum_le_sum (s := (univ : Finset (Fin (h+1))))
    (fun j _ => (bound (i.castSucc,j) (i.succ,j)).1)
  have high := Finset.sum_le_sum (s := (univ : Finset (Fin (h+1))))
    (fun j _ => (bound (i.castSucc,j) (i.succ,j)).2)
  rw [sum_sub_distrib,cut] at low
  rw [sum_add_distrib,cut] at high
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Int.natCast_add,
    Int.natCast_one,mul_one] at low high
  omega


lemma cut_edge {ω : Configuration w h} (cross : Crosses ω)
    {C : Vertex w h → Prop} (sep : Separates leftSide rightSide C) :
    ∃ x y, exits C x y ∧ (openGraph ω).Adj x y := by
  by_contra hn
  obtain ⟨l,r,hl,hr,p⟩ := (crossing_path ω).mp cross
  apply sep.2 r hr
  clear hr
  induction p with
  | refl => exact sep.1 _ hl
  | @tail x y _ xy ih => exact by_contra fun ny => hn ⟨x,y,⟨ih,ny⟩,xy⟩

/-- On either outer cut all pivotal edges point right and at most one is present. -/
lemma outer_score {ω : Configuration w h} (cross : Crosses ω) (i : Fin w)
    (outer : i.val = 0 ∨ i.val+1 = w) :
    0 ≤ columnScore ω i ∧ columnScore ω i ≤ 1 := by
  let A (j : Fin (h+1)) : Vertex w h := (i.castSucc,j)
  let B (j : Fin (h+1)) : Vertex w h := (i.succ,j)
  have no (j) : ¬ OrientedPivotal ω (B j) (A j) := by
    intro hp
    obtain ⟨C,sep,only⟩ := op_forced hp
    have e := ((only (B j) (A j)).mpr ⟨rfl,rfl⟩).1
    rcases outer with h0 | hn
    · exact e.2 (sep.1 _ h0)
    · exact sep.2 (B j) hn e.1
  have unique (j k) (p : OrientedPivotal ω (A j) (B j))
      (q : OrientedPivotal ω (A k) (B k)) : j = k := by
    obtain ⟨C,c,hc⟩ := op_forced p
    obtain ⟨D,d,hd⟩ := op_forced q
    rcases outer with h0 | hn
    · have sep : Separates leftSide rightSide (fun x => C x ∨ D x) :=
        ⟨fun x l => .inl (c.1 x l),fun x r => not_or.mpr ⟨c.2 x r,d.2 x r⟩⟩
      obtain ⟨x,y,⟨s,t⟩,e⟩ := cut_edge cross sep
      obtain ⟨cy,dy⟩ := not_or.mp t
      have l : leftSide x := s.elim
        (fun cx => ((hc x y).mp ⟨⟨cx,cy⟩,e⟩).1.symm ▸ (show leftSide (A j) from h0))
        (fun dx => ((hd x y).mp ⟨⟨dx,dy⟩,e⟩).1.symm ▸ (show leftSide (A k) from h0))
      exact congrArg Prod.snd (((hc x y).mp ⟨⟨c.1 x l,cy⟩,e⟩).1.symm.trans
        ((hd x y).mp ⟨⟨d.1 x l,dy⟩,e⟩).1)
    · have sep : Separates leftSide rightSide (fun x => C x ∧ D x) :=
        ⟨fun x l => ⟨c.1 x l,d.1 x l⟩,fun x r h => c.2 x r h.1⟩
      obtain ⟨x,y,⟨⟨cx,dx⟩,t⟩,e⟩ := cut_edge cross sep
      have r : rightSide y := by
        by_cases cy : C y
        · have dy : ¬ D y := fun dy => t ⟨cy,dy⟩
          rw [((hd x y).mp ⟨⟨dx,dy⟩,e⟩).2]
          exact hn
        · rw [((hc x y).mp ⟨⟨cx,cy⟩,e⟩).2]
          exact hn
      exact congrArg Prod.snd (((hc x y).mp ⟨⟨cx,c.2 y r⟩,e⟩).1.symm.trans
        ((hd x y).mp ⟨⟨dx,d.2 y r⟩,e⟩).1)
  let S := univ.filter fun j => OrientedPivotal ω (A j) (B j)
  have eq : columnScore ω i = (S.card : ℤ) := by
    change (∑ j, score ω (A j) (B j)) = _
    simp only [score, no, if_false, sub_zero, ← sum_filter]
    simp [S]
  have small : S.card ≤ 1 :=
    card_le_one.mpr fun j hj k hk => unique j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
  rw [eq]
  omega

def horizontal (ω : Configuration w h) : ℤ := ∑ i : Fin w, columnScore ω i

/-- Bounds for every spanning configuration. See the accompanying text for
constructions attaining both endpoints. -/
theorem extrema {ω : Configuration w h} (hw : 2 ≤ w) (hh : 1 ≤ h)
    (valid : ω ⊆ (grid w h).edgeFinset) (cross : Crosses ω) :
    - ((w - 2 : ℕ) : ℤ) * (((h - 1) / 3 : ℕ) : ℤ) ≤ horizontal ω ∧
    horizontal ω ≤ (w : ℤ) + ((w - 2 : ℕ) : ℤ) * ((h / 3 : ℕ) : ℤ) := by
  let inner := fun i : Fin w => ¬ (i.val = 0 ∨ i.val+1 = w)
  let edges : Finset (Fin w) := {⟨0,by omega⟩,⟨w-1, by omega⟩}
  have eq : univ.filter inner = univ \ edges := by
    ext x
    simp [edges,inner,Fin.ext_iff]
    omega
  have count : (univ.filter inner).card = w - 2 := by
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have ne : (⟨0,by omega⟩ : Fin w) ≠ ⟨w-1,by omega⟩ := by
      simp only [ne_eq,Fin.ext_iff]; omega
    simp [edges,ne]
  have bounds (i : Fin w) :
      (if inner i then - (((h-1)/3 : ℕ) : ℤ) else 0) ≤ columnScore ω i ∧
      columnScore ω i ≤ 1 + (if inner i then ((h/3 : ℕ) : ℤ) else 0) := by
    by_cases inside : inner i
    · simp only [if_pos inside]
      have := column_bounds valid cross i
      omega
    · simp only [if_neg inside,add_zero]
      exact outer_score cross i (not_not.mp inside)
  have hlo := Finset.sum_le_sum (s := univ) (fun i _ => (bounds i).1)
  have hhi := Finset.sum_le_sum (s := univ) (fun i _ => (bounds i).2)
  rw [← sum_filter,sum_const,count,nsmul_eq_mul] at hlo
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,count,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,mul_one] at hhi
  rw [neg_mul, ← mul_neg]
  exact ⟨hlo,hhi⟩

end
end PercolationExtrema
