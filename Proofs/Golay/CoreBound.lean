import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- The discharging bound for a trivalent network, stated on paired half-edges.
   Each edge carries the number of output leaves subdividing it.
   The tensor-network reduction giving the hypotheses is in the accompanying proof. -/
namespace GolayBound

def fee (s w : ℕ) : ℤ := max (s - (w : ℤ) - 1) 0

theorem incoming (s x y z : ℕ)
    (hs : s ≤ 3) (hx : s + x ≤ 4) (hy : s + y ≤ 4) (hz : s + z ≤ 4)
    (hxy : s + x + y ≤ 5) (hyz : s + y + z ≤ 5) (hxz : s + x + z ≤ 5) :
    max ((x : ℤ) - 1) 0 + max ((y : ℤ) - 1) 0 + max ((z : ℤ) - 1) 0 ≤
      max (6 - 3 * (s : ℤ)) (3 - s) := by
  omega

theorem outgoing (a b c s : ℕ) (hs : s = a + b + c) :
    max (6 - 3 * (s : ℤ)) (3 - s) ≤
      6 - 3 * (s : ℤ) + (fee s a + fee s b + fee s c) := by
  unfold fee
  omega

variable {V : Type} [Fintype V]

def load (w : V × Fin 3 → ℕ) (v : V) : ℕ :=
  w (v, 0) + w (v, 1) + w (v, 2)

def beyond (rev : Equiv.Perm (V × Fin 3)) (w : V × Fin 3 → ℕ)
    (v : V) (i : Fin 3) : ℕ :=
  load w (rev (v,i)).1 - w (rev (v,i))

theorem fee_eq (s w : ℕ) : fee s w = max (((s - w : ℕ) : ℤ) - 1) 0 := by
  unfold fee
  omega

theorem cubic_bound (rev : Equiv.Perm (V × Fin 3)) (w : V × Fin 3 → ℕ)
    (single : ∀ v, load w v ≤ 3)
    (pair : ∀ v i, load w v + beyond rev w v i ≤ 4)
    (triple : ∀ v i j, i ≠ j → load w v + beyond rev w v i + beyond rev w v j ≤ 5) :
    (∑ v, (load w v : ℤ)) ≤ 2 * Fintype.card V := by
  let f : V × Fin 3 → ℤ := fun p => fee (load w p.1) (w p)
  have local_bound (v : V) :
      3 * (load w v : ℤ) + (∑ i : Fin 3, f (rev (v,i))) ≤
        6 + (∑ i : Fin 3, f (v,i)) := by
    have h := incoming _ _ _ _ (single v) (pair v 0) (pair v 1) (pair v 2)
      (triple v 0 1 (by decide)) (triple v 1 2 (by decide)) (triple v 0 2 (by decide))
    have h' := h.trans (outgoing _ _ _ _ (show load w v = w (v,0) + w (v,1) + w (v,2) from rfl))
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have eq (i : Fin 3) :
        f (rev (v,i)) = max ((beyond rev w v i : ℤ) - 1) 0 := fee_eq _ _
    rw [eq, eq, eq]
    change _ ≤ 6 + (fee (load w v) (w (v,0)) + fee (load w v) (w (v,1)) + fee (load w v) (w (v,2)))
    omega
  have balance : (∑ v, ∑ i : Fin 3, f (rev (v,i))) = ∑ v, ∑ i : Fin 3, f (v,i) := by
    simpa only [Fintype.sum_prod_type] using Equiv.sum_comp rev f
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => local_bound v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, balance, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  omega

theorem with_ancillas (rev : Equiv.Perm (V × Fin 3)) (w : V × Fin 3 → ℕ) (n m a : ℕ)
    (single : ∀ v, load w v ≤ 3)
    (pair : ∀ v i, load w v + beyond rev w v i ≤ 4)
    (triple : ∀ v i j, i ≠ j → load w v + beyond rev w v i + beyond rev w v j ≤ 5)
    (outputs : (∑ v, (load w v : ℤ)) = 2 * n)
    (size : Fintype.card V + 2 * n + 2 * a ≤ 2 * m) :
    (3 * n + 1) / 2 + a ≤ m := by
  have h := cubic_bound rev w single pair triple
  omega

/-- A connected circuit component on n+a wires with m two-wire gates has
    2m original vertices, 3m-(n+a) internal edges and n free output legs.
    After suppressing leaves and bivalent vertices, t+n trivalent
    vertices remain. The difference of internal edges and vertices
    is invariant. A subsequent minimization can only decrease t. -/
theorem network_size (n a m t tmin edges : ℕ)
    (degrees : 2 * edges + n = 3 * (t + n))
    (invariant : edges + n + a = m + (t + n))
    (minimal : tmin ≤ t) :
    tmin + 2 * n + 2 * a ≤ 2 * m := by
  omega

/-- Once a cut touches at most b marks, every surplus internal edge
    accounts for at most two repeated incidences. -/
theorem cut_to_path (r h k outside b repeats : ℕ)
    (small : r ≤ 3) (boundary : b + 2 * h = r + 2)
    (far : 6 ≤ outside) (rank : min 6 (min k outside) ≤ b)
    (overcount : repeats ≤ 2 * h) :
    k + repeats ≤ r + 2 := by
  omega

theorem parallel_return (u v e f k : ℕ)
    (counts : u + v = k + e + f) (he : e ≤ v) (hf : f ≤ u)
    (inside : u ≤ k) (cut : k ≤ 2) :
    u + (v - e) + (u - f) ≤ 5 := by
  omega

theorem gate_bound (rev : Equiv.Perm (V × Fin 3)) (w : V × Fin 3 → ℕ) (m : ℕ)
    (single : ∀ v, load w v ≤ 3)
    (pair : ∀ v i, load w v + beyond rev w v i ≤ 4)
    (triple : ∀ v i j, i ≠ j → load w v + beyond rev w v i + beyond rev w v j ≤ 5)
    (outputs : (∑ v, (load w v : ℤ)) = 46)
    (size : Fintype.card V + 46 ≤ 2 * m) : 35 ≤ m := by
  have h := cubic_bound rev w single pair triple
  omega

end GolayBound
