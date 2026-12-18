import Proofs.Percolation.Grid

open Finset
open PercolationGrid
open scoped BigOperators
noncomputable section
namespace SignedContacts
variable {w h : ℕ}

open scoped Classical

/-- Two boundary clusters touch along an ordered edge in a noncrossing sample.
The edge state itself is not specified. -/
def Touch (ω : Configuration w h) (u v : Vertex w h) : Prop :=
  (grid w h).Adj u v ∧ ¬ Crosses ω ∧
  (∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph ω).Reachable l u) ∧
  (∃ r : Vertex w h, r.1.val = w ∧ (openGraph ω).Reachable v r)

lemma closed_of_touch {ω : Configuration w h} {u v : Vertex w h}
    (ht : Touch ω u v) : s(u,v) ∉ ω := by
  obtain ⟨adj, nc, ⟨l, hl, lu⟩, r, hr, vr⟩ := ht
  intro e
  have uv : (openGraph ω).Adj u v :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨e, adj.ne⟩
  exact nc ⟨l, r, hl, hr, (lu.trans uv.reachable).trans vr⟩

lemma cross_of_touch {ω : Configuration w h} {u v : Vertex w h}
    (ht : Touch ω u v) : Crosses (insert s(u,v) ω) := by
  obtain ⟨adj, _, ⟨l, hl, lu⟩, r, hr, vr⟩ := ht
  have uv : (openGraph (insert s(u,v) ω)).Adj u v :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨show s(u,v) ∈ insert s(u,v) ω from mem_insert_self _ _, adj.ne⟩
  have sub : openGraph ω ≤ openGraph (insert s(u,v) ω) :=
    SimpleGraph.fromEdgeSet_mono (by intro a ha; exact Finset.mem_insert_of_mem ha)
  exact ⟨l, r, hl, hr, ((lu.mono sub).trans uv.reachable).trans (vr.mono sub)⟩

/-- Insertion and erasure give inverse maps, with no factor of two. -/
theorem oriented_sum (u v : Vertex w h) (b : ℤ) :
    (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses,
       if OrientedPivotal ω u v then b else 0) =
    ∑ ω ∈ (grid w h).edgeFinset.powerset, if Touch ω u v then b else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun ω _ => ω.erase s(u,v)) (fun ω _ => insert s(u,v) ω)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ω hω
    obtain ⟨h0, hp⟩ := mem_filter.mp hω
    have hs := mem_powerset.mp (mem_filter.mp h0).1
    have adj : (grid w h).Adj u v := SimpleGraph.mem_edgeFinset.mp (hs hp.1)
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), adj, hp.2⟩
  · intro ω hω
    obtain ⟨h0, ht⟩ := mem_filter.mp hω
    have he : s(u,v) ∈ (grid w h).edgeFinset := SimpleGraph.mem_edgeFinset.mpr ht.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset he (mem_powerset.mp h0)), cross_of_touch ht⟩, ?_⟩
    unfold OrientedPivotal
    rw [erase_insert (closed_of_touch ht)]
    exact ⟨mem_insert_self _ _, ht.2⟩
  · intro ω hω
    exact insert_erase (mem_filter.mp hω).2.1
  · intro ω hω
    exact erase_insert (closed_of_touch (mem_filter.mp hω).2)

/-- The contact formula works even for a nonsymmetric test function. -/
theorem weighted (f : Vertex w h → Vertex w h → ℤ) :
    (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses,
      ∑ u, ∑ v, if OrientedPivotal ω u v then f u v else 0) =
    ∑ ω ∈ (grid w h).edgeFinset.powerset,
      ∑ u, ∑ v, if Touch ω u v then f u v else 0 := by
  rw [sum_comm, sum_comm (s := (grid w h).edgeFinset.powerset)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_comm (s := (grid w h).edgeFinset.powerset)]
  exact sum_congr rfl fun v _ => oriented_sum u v (f u v)

def contactScore (ω : Configuration w h) : ℤ :=
  ∑ u, ∑ v, if Touch ω u v then
      (if squaredRadius u < squaredRadius v then 1 else -1) else 0

/-- The denominator counts crossings even though the numerator is computed
on their complement. Valid even at zero width or zero height. -/
theorem mean_eq (w h : ℕ) :
    expectedSignedCount w h =
      ((∑ ω ∈ (grid w h).edgeFinset.powerset, contactScore ω : ℤ) : ℝ) /
        ((grid w h).edgeFinset.powerset.filter Crosses).card := by
  unfold expectedSignedCount
  dsimp only
  congr 1
  rw [← Int.cast_sum]
  exact congrArg (Int.cast : ℤ → ℝ)
    (weighted (w := w) (h := h) fun u v => if squaredRadius u < squaredRadius v then 1 else -1)


/-- The imbalance across a bond counts the two possible ways the boundary
clusters can attach to its endpoints. No deletion test occurs on this side. -/
def imbalance (w h : ℕ) (u v : Vertex w h) : ℤ :=
  let states := (grid w h).edgeFinset.powerset
  ((states.filter fun ω => Touch ω u v).card : ℤ) -
    ((states.filter fun ω => Touch ω v u).card : ℤ)

theorem weighted_imbalance (f : Vertex w h → Vertex w h → ℤ) :
    (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses,
      ∑ u, ∑ v, if OrientedPivotal ω u v then f u v - f v u else 0) =
    ∑ u, ∑ v, f u v * imbalance w h u v := by
  let t (u v : Vertex w h) : ℤ :=
    (((grid w h).edgeFinset.powerset.filter (fun ω => Touch ω u v)).card : ℤ)
  have aux (g : Vertex w h → Vertex w h → ℤ) :
      (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses,
        ∑ u, ∑ v, if OrientedPivotal ω u v then g u v else 0) =
      ∑ u, ∑ v, g u v * t u v := by
    rw [weighted, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [aux (fun u v => f u v - f v u)]
  change _ = ∑ u, ∑ v, f u v * (t u v - t v u)
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  exact sum_comm


lemma radius_ne {u v : Vertex w h} (huv : (grid w h).Adj u v) :
    squaredRadius u ≠ squaredRadius v := by
  change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 at huv
  unfold Nat.dist at huv
  unfold squaredRadius
  rcases (show (u.1.val = v.1.val ∧ u.2.val ≠ v.2.val) ∨
      (u.2.val = v.2.val ∧ u.1.val ≠ v.1.val) by omega) with ⟨eq, ne⟩ | ⟨eq, ne⟩
  · rw [eq]
    exact fun he => ne (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (Nat.add_left_cancel he))
  · rw [eq]
    exact fun he => ne (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (Nat.add_right_cancel he))

theorem radial (w h : ℕ) :
    expectedSignedCount w h =
      ((∑ u, ∑ v, if squaredRadius u < squaredRadius v then imbalance w h u v else 0 : ℤ) : ℝ)
      / ((grid w h).edgeFinset.powerset.filter Crosses).card := by
  let f (u v : Vertex w h) : ℤ := if squaredRadius u < squaredRadius v then 1 else 0
  unfold expectedSignedCount
  dsimp only
  congr 1
  rw [← Int.cast_sum]
  apply congrArg (Int.cast : ℤ → ℝ)
  refine Eq.trans ?_ ((weighted_imbalance f).trans ?_)
  · refine sum_congr rfl fun ω ho => ?_
    unfold signedCount
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hp : OrientedPivotal ω u v
    · have hne := radius_ne (show (grid w h).Adj u v from
        SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp (mem_filter.mp ho).1 hp.1))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [f, hp, hlt, not_lt.mpr hlt.le]
      · simp [f, hp, hgt, not_lt.mpr hgt.le]
    · simp [hp]
  · simp [f, ite_mul]
end SignedContacts
end
