import Proofs.Percolation.Contacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two terminal contacts separated by an internally wired segment. -/
open Finset PercolationGrid
open scoped Classical
noncomputable section

namespace PivotalGaps
variable {w h : ℕ}
local notation "V" => Vertex w h
local notation "C" => Configuration w h

def Left (a : C) (x : V) : Prop :=
  ∃ l : V, l.1.val = 0 ∧ (openGraph a).Reachable l x

def Right (a : C) (x : V) : Prop :=
  ∃ r : V, r.1.val = w ∧ (openGraph a).Reachable x r

private theorem avoid {a : C} {p q l x : V}
    (hp : ¬ (openGraph a).Reachable l p) (hq : ¬ (openGraph a).Reachable l q)
    (hx : (openGraph (insert s(p,q) a)).Reachable l x) :
    (openGraph a).Reachable l x := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hx
  induction hx with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail y z _ hyz ih =>
    obtain ⟨e, ne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hyz
    have mem : s(y,z) ∈ insert s(p,q) a := e
    rcases mem_insert.mp mem with eq | old
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact (hp ih).elim
      · exact (hq ih).elim
    · have ad : (openGraph a).Adj y z := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨old,ne⟩
      exact ih.trans ad.reachable

private theorem grows (a : C) (p q : V) :
    openGraph a ≤ openGraph (insert s(p,q) a) :=
  SimpleGraph.fromEdgeSet_mono (by intro e he; exact mem_insert_of_mem he)

private theorem link (a : C) {p q : V} (ne : p ≠ q) :
    (openGraph (insert s(p,q) a)).Reachable p q := by
  have adj : (openGraph (insert s(p,q) a)).Adj p q :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨show s(p,q) ∈ insert s(p,q) a from mem_insert_self _ _,ne⟩
  exact adj.reachable

private theorem separate {a : C} {p : V} (nc : ¬ Crosses a) (l : Left a p) (r : Right a p) :
    False := by
  obtain ⟨u,hu,up⟩ := l
  obtain ⟨v,hv,pv⟩ := r
  exact nc ⟨u,v,hu,hv,up.trans pv⟩

private theorem fromLeft {a : C} {x y : V} (l : Left a x) (t : (openGraph a).Reachable x y) :
    Left a y := by
  obtain ⟨u,hu,ux⟩ := l
  exact ⟨u,hu,ux.trans t⟩

private theorem toRight {a : C} {x y : V} (r : Right a y) (t : (openGraph a).Reachable x y) :
    Right a x := by
  obtain ⟨u,hu,yu⟩ := r
  exact ⟨u,hu,t.trans yu⟩

/-- The gap has left and right ends and a neutral middle component.
The two inner endpoints p and q may coincide. -/
def Gap (a : C) (u p q v : V) : Prop :=
  ¬ Crosses a ∧ Left a u ∧ Right a v ∧ ¬ Left a p ∧ ¬ Right a q

/-- With both end edges absent and p connected to q, opening the two
ends gives two forward pivotals exactly for an oriented gap. -/
theorem fill (a : C) (u p q v : V) (up : u ≠ p) (qv : q ≠ v)
    (diff : s(u,p) ≠ s(q,v)) (m1 : s(u,p) ∉ a) (m2 : s(q,v) ∉ a)
    (mid : (openGraph a).Reachable p q) :
    Gap a u p q v ↔
      let b := insert s(u,p) (insert s(q,v) a)
      OrientedPivotal b u p ∧ OrientedPivotal b q v := by
  dsimp only [OrientedPivotal]
  rw [erase_insert (show s(u,p) ∉ insert s(q,v) a from by simp [diff,m1]),
      erase_insert_of_ne diff, erase_insert m2]
  have e := grows a u p
  have f := grows a q v
  constructor
  · rintro ⟨nc,lu,rv,np,nq⟩
    have nleft : ¬ Left a q := fun hq => np (fromLeft hq mid.symm)
    have nright : ¬ Right a p := fun hp => nq (toRight hp mid.symm)
    have cl : ¬ Crosses (insert s(q,v) a) := by
      rintro ⟨l,r,hl,hr,path⟩
      exact nc ⟨l,r,hl,hr,avoid (fun t => nleft ⟨l,hl,t⟩)
        (fun t => separate nc ⟨l,hl,t⟩ rv) path⟩
    have cr : ¬ Crosses (insert s(u,p) a) := by
      rintro ⟨l,r,hl,hr,path⟩
      have t := avoid (a := a) (fun t => separate nc lu ⟨r,hr,t.symm⟩)
        (fun t => nright ⟨r,hr,t.symm⟩) path.symm
      exact nc ⟨l,r,hl,hr,t.symm⟩
    obtain ⟨l,hl,pathl⟩ := lu
    obtain ⟨r,hr,pathr⟩ := rv
    exact ⟨⟨mem_insert_self _ _,cl,⟨l,hl,pathl.mono f⟩,r,hr,
      (mid.mono f).trans ((link a qv).trans (pathr.mono f))⟩,
      mem_insert_of_mem (mem_insert_self _ _),cr,⟨l,hl,
        (pathl.mono e).trans ((link a up).trans (mid.mono e))⟩,r,hr,pathr.mono e⟩
  · rintro ⟨⟨_,cl,⟨l,hl,lu⟩,pr⟩,_,cr,lq,⟨r,hr,vr⟩⟩
    have np : ¬ Left a p := by
      rintro ⟨i,hi,ip⟩
      exact separate cl ⟨i,hi,ip.mono f⟩ pr
    have nq : ¬ Right a q := by
      rintro ⟨i,hi,qi⟩
      exact separate cr lq ⟨i,hi,qi.mono e⟩
    have nlq : ¬ Left a q := fun t => np (fromLeft t mid.symm)
    have nrp : ¬ Right a p := fun t => nq (toRight t mid.symm)
    have nlv : ¬ Left a v := by
      rintro ⟨i,hi,iv⟩
      exact cr ⟨i,r,hi,hr,(iv.mono e).trans vr⟩
    have nru : ¬ Right a u := by
      rintro ⟨i,hi,ui⟩
      exact cl ⟨l,i,hl,hi,lu.trans (ui.mono f)⟩
    refine ⟨?_,⟨l,hl,avoid (fun t => nlq ⟨l,hl,t⟩) (fun t => nlv ⟨l,hl,t⟩) lu⟩,
      ⟨r,hr,(avoid (fun t => nru ⟨r,hr,t.symm⟩) (fun t => nrp ⟨r,hr,t.symm⟩) vr.symm).symm⟩,
      np,nq⟩
    rintro ⟨i,j,hi,hj,t⟩
    exact cl ⟨i,j,hi,hj,t.mono f⟩

/-- Joining vertices outside both terminal clusters preserves both clusters. -/
theorem neutral (a : C) (p q : V)
    (lp : ¬ Left a p) (lq : ¬ Left a q) (rp : ¬ Right a p) (rq : ¬ Right a q) :
    let b := insert s(p,q) a
    (∀ x, Left b x ↔ Left a x) ∧ (∀ x, Right b x ↔ Right a x) ∧
      (Crosses b ↔ Crosses a) := by
  have g := grows a p q
  refine ⟨fun x => ⟨?_,?_⟩,fun x => ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,avoid (fun h => lp ⟨i,hi,h⟩) (fun h => lq ⟨i,hi,h⟩) t⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,t.mono g⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,(avoid (fun h => rp ⟨i,hi,h.symm⟩) (fun h => rq ⟨i,hi,h.symm⟩) t.symm).symm⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,t.mono g⟩
  · rintro ⟨i,j,hi,hj,t⟩
    exact ⟨i,j,hi,hj,avoid (fun h => lp ⟨i,hi,h⟩) (fun h => lq ⟨i,hi,h⟩) t⟩
  · rintro ⟨i,j,hi,hj,t⟩
    exact ⟨i,j,hi,hj,t.mono g⟩

/-- For fixed exterior bonds, allow arbitrary internal subsets.
All of them give a gap or none do. -/
theorem choices (inside : Finset (Sym2 V)) (good : Configuration w h → Prop) (b : Prop)
    (test : ∀ t ∈ inside.powerset, good t ↔ b) :
    (inside.powerset.filter good).card = if b then 2^inside.card else 0 := by
  rw [filter_congr test]
  by_cases hb : b <;> simp [hb]

/-- Row data in traversal order. The sign of a transition is the drop
of the indicator of belonging to the source component. -/
def row (x : ℤ) : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (d,y)::t, r => (if d ≤ r then x-y else 0) + row y t r

def last (x : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => x
  | (_,y)::t => last y t

def lengthSum : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (d,_)::t => d + lengthSum t

theorem telescope (t : List (ℕ × ℤ)) (x : ℤ) (r : ℕ) (h : lengthSum t ≤ r) :
    row x t r = x - last x t := by
  induction t generalizing x with
  | nil => simp [row,last]
  | cons p t ih =>
    obtain ⟨d,y⟩ := p
    rw [lengthSum] at h
    rw [row,last,if_pos (show d ≤ r by omega),ih y (by omega)]
    ring

/-- If the width is at most twice the cutoff plus one, at most
one omitted jump remains. No cancellation across rows is needed. -/
theorem half (t : List (ℕ × ℤ)) (x : ℤ) (r : ℕ) (h : lengthSum t ≤ 2*r + 1)
    (hx : x = 0 ∨ x = 1) (bits : ∀ b ∈ t, b.2 = 0 ∨ b.2 = 1) :
    x - last x t - 1 ≤ row x t r := by
  induction t generalizing x with
  | nil => simp [row,last]
  | cons p t ih =>
    obtain ⟨d,y⟩ := p
    rw [lengthSum] at h
    have hy : y = 0 ∨ y = 1 := bits (d,y) (by simp)
    rw [row,last]
    split
    · have l := ih y (by omega) hy (fun b hb => bits b (List.mem_cons_of_mem _ hb))
      omega
    · rw [telescope t y r (by omega)]
      omega

/-- A signed comparison between the short and next bins may have
scale-dependent additive gains and losses. No sign assumption on G. -/
theorem scale (G gain : ℕ → ℝ) (N : ℕ)
    (step : ∀ j < N, 2 * (2:ℝ)^j * gain j ≤ 2 * G (2^j) - G (2^(j+1))) :
    G (2^N) + (2:ℝ)^N * (∑ j ∈ range N, gain j) ≤ (2:ℝ)^N * G 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => step j (by omega))
    have here := step n (by omega)
    rw [pow_succ (2:ℝ), sum_range_succ]
    linarith only [prev, here]

/-- A uniform additive surplus yields logarithmic growth even allowing a
bounded negative endpoint correction. -/
theorem lower (G : ℕ → ℝ) (N : ℕ) (c B : ℝ)
    (step : ∀ j < N, 2 * (2:ℝ)^j * c ≤ 2 * G (2^j) - G (2^(j+1)))
    (endpoint : -(2:ℝ)^N * B ≤ G (2^N)) : N*c - B ≤ G 1 := by
  have tot := scale G (fun _ => c) N step
  simp only [sum_const,card_range,nsmul_eq_mul] at tot
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^N from pow_pos (by norm_num) _)
  linarith only [tot,endpoint]

end PivotalGaps
