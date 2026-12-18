import Proofs.Percolation.Contacts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Powerset

open Finset PercolationGrid SignedContacts
open scoped Classical

noncomputable section
namespace DirectedResponse

variable {w h : ℕ}

/-- Bernoulli average of a statistic of the set of activated arcs. -/
def mix {α : Type} (arcs : Finset α) (g : Finset α → ℝ) (p : ℝ) : ℝ :=
  ∑ A ∈ arcs.powerset, p ^ A.card * (1 - p) ^ (arcs.card - A.card) * g A

theorem mix_slope {α : Type} (arcs : Finset α) (g : Finset α → ℝ) (hg : g ∅ = 0) :
    HasDerivAt (mix arcs g) (∑ e ∈ arcs, g {e}) 0 := by
  have sums : (∑ e ∈ arcs, g {e}) =
      ∑ A ∈ arcs.powerset, if A.card = 1 then g A else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun e _ => {e}) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      simp [he]
    · intro a _ b _ hab
      simpa using hab
    · intro A hA
      obtain ⟨h, hc⟩ := mem_filter.mp hA
      obtain ⟨a, rfl⟩ := card_eq_one.mp hc
      exact ⟨a, by simpa using h, rfl⟩
  rw [sums]
  unfold mix
  apply HasDerivAt.fun_sum
  intro A _
  have hd := ((((hasDerivAt_id' (0 : ℝ)).fun_pow A.card).fun_mul
      (((hasDerivAt_id' (0 : ℝ)).const_sub 1).fun_pow (arcs.card - A.card))).mul_const (g A))
  by_cases z : A.card = 0
  · have emp := card_eq_zero.mp z
    subst A
    simpa [hg] using hd
  by_cases one : A.card = 1
  · simpa [one] using hd
  · have nz : A.card - 1 ≠ 0 := by omega
    simpa [one, zero_pow z, zero_pow nz] using hd

abbrev Arc (w h : ℕ) := Vertex w h × Vertex w h

def directed (ω : Configuration w h) (D : Finset (Arc w h)) : Prop :=
  ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
    Relation.ReflTransGen (fun u v => (openGraph ω).Adj u v ∨ (u,v) ∈ D) l r

lemma directed_empty (ω : Configuration w h) : directed ω ∅ ↔ Crosses ω := by
  simp [directed, Crosses, SimpleGraph.reachable_iff_reflTransGen]

lemma one_arc (ω : Configuration w h) (u v : Vertex w h) (adj : (grid w h).Adj u v) :
    (¬ Crosses ω ∧ directed ω {(u,v)}) ↔ Touch ω u v := by
  let R := fun x y => (openGraph ω).Adj x y ∨ (x,y) ∈ ({(u,v)} : Finset (Arc w h))
  have paths (l r : Vertex w h) (p : Relation.ReflTransGen R l r) :
      (openGraph ω).Reachable l r ∨
        ((openGraph ω).Reachable l u ∧ (openGraph ω).Reachable v r) := by
    induction p with
    | refl => exact Or.inl .rfl
    | @tail x y _ step ih =>
      rcases step with a | b
      · rcases ih with lx | ⟨lu, vx⟩
        · exact Or.inl (lx.trans a.reachable)
        · exact Or.inr ⟨lu, vx.trans a.reachable⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton.mp b)
        exact Or.inr ⟨ih.elim id And.left, .rfl⟩
  constructor
  · rintro ⟨nc, l, r, hl, hr, p⟩
    obtain ⟨lu, vr⟩ := (paths l r p).resolve_left (fun lr => nc ⟨l,r,hl,hr,lr⟩)
    exact ⟨adj, nc, ⟨l,hl,lu⟩, r,hr,vr⟩
  · rintro ⟨_, nc, ⟨l,hl,lu⟩,r,hr,vr⟩
    have sub : (openGraph ω).Adj ≤ R := fun _ _ e => Or.inl e
    have add : Relation.ReflTransGen R u v := .single (Or.inr (mem_singleton_self _))
    rw [SimpleGraph.reachable_iff_reflTransGen] at lu vr
    exact ⟨nc, l, r, hl, hr,
      ((Relation.ReflTransGen.mono sub _ _ lu).trans add).trans (Relation.ReflTransGen.mono sub _ _ vr)⟩

def eligible (w h : ℕ) (mask : Vertex w h → Vertex w h → Prop) : Finset (Arc w h) :=
  (univ ×ˢ univ).filter fun e => (grid w h).Adj e.1 e.2 ∧ mask e.1 e.2

def gained (ω : Configuration w h) (D : Finset (Arc w h)) : ℝ :=
  if ¬ Crosses ω ∧ directed ω D then 1 else 0

def gain (w h : ℕ) (mask : Vertex w h → Vertex w h → Prop) (p : ℝ) : ℝ :=
  ∑ ω ∈ (grid w h).edgeFinset.powerset, mix (eligible w h mask) (gained ω) p

def pairs (u v : Vertex w h) : ℝ :=
  (((grid w h).edgeFinset.powerset.filter fun ω => Touch ω u v).card : ℝ)

theorem gain_slope (mask : Vertex w h → Vertex w h → Prop) :
    HasDerivAt (gain w h mask) (∑ u, ∑ v, if mask u v then pairs u v else 0) 0 := by
  let configs := (grid w h).edgeFinset.powerset
  have eq : (∑ ω ∈ configs, ∑ e ∈ eligible w h mask, gained ω {e}) =
      ∑ u, ∑ v, if mask u v then pairs u v else 0 := by
    rw [sum_comm]
    unfold eligible
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hm : mask u v
    · by_cases adj : (grid w h).Adj u v
      · simp only [hm, adj, and_self, if_true]
        unfold pairs gained
        simp only [one_arc _ _ _ adj, ← sum_filter]
        simp [configs]
      · have bad (ω : Configuration w h) : ¬ Touch ω u v := fun ht => adj ht.1
        simp [hm, adj, pairs, bad]
    · simp [hm]
  rw [← eq]
  unfold gain
  exact HasDerivAt.fun_sum fun ω _ =>
    mix_slope _ _ (by simp [gained, directed_empty])

/-- Outward versus inward gain, divided by the original crossing count. -/
def response (w h : ℕ) (p : ℝ) : ℝ :=
  (gain w h (fun u v => squaredRadius u < squaredRadius v) p -
   gain w h (fun u v => squaredRadius v < squaredRadius u) p) /
   ((grid w h).edgeFinset.powerset.filter Crosses).card

/-- First variation of crossing under independent one-way additions. -/
theorem response_slope (w h : ℕ) :
    HasDerivAt (response w h) (expectedSignedCount w h) 0 := by
  let outward := fun u v : Vertex w h => squaredRadius u < squaredRadius v
  have hd := ((gain_slope outward).sub (gain_slope fun u v => outward v u)).div_const
    (((grid w h).edgeFinset.powerset.filter Crosses).card : ℝ)
  rw [radial]
  convert hd using 1 <;> try rfl
  conv_rhs => lhs; rhs; rw [sum_comm]
  simp only [Int.cast_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hu : squaredRadius u < squaredRadius v
  · simp [hu, outward, imbalance, pairs]
  · simp [hu, outward]


end DirectedResponse
end
