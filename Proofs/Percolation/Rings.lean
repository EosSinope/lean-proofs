import Proofs.Percolation.Grid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped Classical
noncomputable section
namespace PivotalRings
/-- A ring admits two orders of the through connections. The probabilities
are conditional on transmission. -/
theorem two_orders {p q b : ℝ} (total : p + q = 1)
    (lowP : b ≤ 2*p) (lowQ : b ≤ 2*q) : |p-q| ≤ 1-b := by
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Average a product of contraction factors. The weights can be the
masses of the exposed states restricted to the pivotal event. Their
exception indicators need not be independent. -/
theorem contract {α ι : Type*} (S : Finset α) (I : Finset ι)
    (mass multiplier : α → ℝ) (flag bias : α → ι → ℝ)
    (A b u : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (pos : ∀ x ∈ S, 0 ≤ mass x)
    (scale : ∀ x ∈ S, |multiplier x| ≤ 1)
    (one : ∀ x ∈ S, ∀ i ∈ I, |bias x i| ≤ b * flag x i + (1-b))
    (rare : ∀ J ∈ I.powerset, (∑ x ∈ S, mass x * ∏ i ∈ J, flag x i) ≤ A * u^J.card) :
    |∑ x ∈ S, mass x * multiplier x * ∏ i ∈ I, bias x i| ≤
      A * (1-b+b*u)^I.card := by
  let weight (J : Finset ι) := b^J.card * (1-b)^(I \ J).card
  calc
    _ ≤ ∑ x ∈ S, |mass x * multiplier x * ∏ i ∈ I, bias x i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, mass x * ∏ i ∈ I, (b * flag x i + (1-b)) := by
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (pos x hx),abs_prod]
      apply mul_le_mul _ (prod_le_prod (fun _ _ => abs_nonneg _) (one x hx))
        (prod_nonneg fun _ _ => abs_nonneg _) (pos x hx)
      exact mul_le_of_le_one_right (pos x hx) (scale x hx)
    _ = ∑ x ∈ S, ∑ J ∈ I.powerset, weight J * (mass x * ∏ i ∈ J, flag x i) := by
      refine sum_congr rfl fun x _ => ?_
      rw [prod_add,mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_mul_distrib,prod_const,prod_const]
      unfold weight
      ring
    _ ≤ ∑ J ∈ I.powerset, weight J * (A * u^J.card) := by
      rw [sum_comm]
      refine sum_le_sum fun J hJ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rare J hJ)
        (mul_nonneg (pow_nonneg hb _) (pow_nonneg (sub_nonneg.mpr hb') _))
    _ = A * (1-b+b*u)^I.card := by
      rw [add_comm (1-b), ← prod_const (s := I), prod_add, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_const,prod_const,mul_pow]
      unfold weight
      ring

/-- Sum over the set of rings at which the two arms exchange places.
Failed rings may be represented by p = 1, q = 0 and flag = 1. -/
theorem signed_orders {α ι : Type*} (S : Finset α) (I : Finset ι)
    (m a : α → ℝ) (flag p q : α → ι → ℝ)
    (A b u : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (pos : ∀ x ∈ S, 0 ≤ m x)
    (scale : ∀ x ∈ S, |a x| ≤ 1)
    (total : ∀ x ∈ S, ∀ i ∈ I, p x i + q x i = 1)
    (left : ∀ x ∈ S, ∀ i ∈ I, b * (1-flag x i) ≤ 2*p x i)
    (right : ∀ x ∈ S, ∀ i ∈ I, b * (1-flag x i) ≤ 2*q x i)
    (rare : ∀ J ∈ I.powerset, (∑ x ∈ S, m x * ∏ i ∈ J, flag x i) ≤ A * u^J.card) :
    |∑ x ∈ S, m x * a x *
      ∑ J ∈ I.powerset, (-1:ℝ)^J.card * (∏ i ∈ J, q x i) * ∏ i ∈ I \ J, p x i| ≤
      A * (1-b+b*u)^I.card := by
  have eq (x) : (∑ J ∈ I.powerset, (-1:ℝ)^J.card * (∏ i ∈ J, q x i) *
      ∏ i ∈ I \ J, p x i) = ∏ i ∈ I, (p x i - q x i) := by
    have e (i) : p x i - q x i = -1 * q x i + p x i := by ring
    simp only [e,prod_add,prod_mul_distrib,prod_const]
  simp only [eq]
  refine contract S I m a flag (fun x i => p x i - q x i) A b u hb hb' pos scale ?_ rare
  intro x hx i hi
  have z := two_orders (total x hx i hi) (left x hx i hi) (right x hx i hi)
  linarith only [z]

/-- Clip at unit magnitude, with a linear response on [-B,B]. -/
def clip (B x : ℝ) : ℝ := -max (-max (x/B) (-1)) (-1)

lemma clip_bound (B x : ℝ) : |clip B x| ≤ 1 := by
  unfold clip
  rw [abs_le]
  have u := le_max_right (-max (x/B) (-1)) (-1)
  have v := le_max_right (x/B) (-1:ℝ)
  constructor
  · have z : max (-max (x/B) (-1)) (-1) ≤ 1 := max_le (by linarith) (by linarith)
    linarith
  · linarith

lemma clip_difference {B : ℝ} (hb : 0 < B) (x y : ℝ) :
    |clip B x - clip B y| ≤ |x-y|/B := by
  unfold clip
  rw [neg_sub_neg]
  apply le_trans (abs_max_sub_max_le_abs _ _ _)
  rw [neg_sub_neg]
  apply le_trans (abs_max_sub_max_le_abs _ _ _)
  rw [← sub_div,abs_div,abs_of_pos hb]

lemma clip_lower {B : ℝ} (hb : 0 < B) (x : ℝ) :
    |x| ≤ B + x * clip B x := by
  unfold clip
  rcases le_total B x with hi | hi
  · have u : 1 ≤ x/B := (le_div_iff₀ hb).mpr (by linarith)
    rw [max_eq_left (by linarith : -1 ≤ x/B), max_eq_right (by linarith : -(x/B) ≤ -1)]
    rw [abs_of_nonneg (by linarith : 0 ≤ x)]
    linarith
  rcases le_total x (-B) with lo | lo
  · have v : x/B ≤ -1 := (div_le_iff₀ hb).mpr (by linarith)
    rw [max_eq_right v,max_eq_left (by norm_num : (-1:ℝ) ≤ - -1)]
    rw [abs_of_nonpos (by linarith : x ≤ 0)]
    linarith
  have v : -1 ≤ x/B := (le_div_iff₀ hb).mpr (by linarith)
  have u : x/B ≤ 1 := (div_le_iff₀ hb).mpr (by linarith)
  rw [max_eq_left v,max_eq_left (by linarith : -1 ≤ -(x/B)),neg_neg,← mul_div_assoc]
  exact (abs_le.mpr ⟨lo,hi⟩).trans
    (le_add_of_nonneg_right (div_nonneg (mul_self_nonneg _) hb.le))

/-- Exterior testing controls the mean of the absolute sum. -/
theorem exterior {Ω E : Type*} (S : Finset Ω) (I : Finset E)
    (H : Ω → ℝ) (part far : E → Ω → ℝ) {B D : ℝ} (hb : 0 < B)
    (decomp : ∀ x ∈ S, H x = ∑ i ∈ I, part i x)
    (localBound : ∀ i ∈ I, ∀ x ∈ S, part i x ≠ 0 → |H x - far i x| ≤ D) :
    ∑ x ∈ S, |H x| ≤ S.card * B +
      (∑ i ∈ I, |∑ x ∈ S, part i x * clip B (far i x)|) +
        D / B * ∑ i ∈ I, ∑ x ∈ S, |part i x| := by
  have one (i) (hi : i ∈ I) (x) (hx : x ∈ S) :
      part i x * clip B (H x) ≤
        part i x * clip B (far i x) + D / B * |part i x| := by
    by_cases v : part i x = 0
    · simp [v]
    have b := (clip_difference hb (H x) (far i x)).trans
      (div_le_div_of_nonneg_right (localBound i hi x hx v) hb.le)
    have h := mul_le_mul_of_nonneg_right b (abs_nonneg (part i x))
    rw [← abs_mul] at h
    linarith only [(le_abs_self _).trans h]
  calc
    _ ≤ ∑ x ∈ S, (B + H x * clip B (H x)) :=
      sum_le_sum fun _ _ => clip_lower hb _
    _ = S.card * B + ∑ i ∈ I, ∑ x ∈ S, part i x * clip B (H x) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_right_inj, sum_comm (s := I)]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_mul,← decomp x hx]
    _ ≤ S.card * B + ∑ i ∈ I, (|∑ x ∈ S, part i x * clip B (far i x)| +
          D / B * ∑ x ∈ S, |part i x|) := by
      apply add_le_add le_rfl
      refine sum_le_sum fun i hi => (sum_le_sum (one i hi)).trans ?_
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (le_abs_self _) le_rfl
    _ = _ := by rw [sum_add_distrib,← mul_sum,add_assoc]

open PercolationGrid

/-- An application to the original direction convention. Both orders are
included in the index set, with only the traversed order contributing. -/
def ordered {w h : ℕ} (e : Vertex w h × Vertex w h) (ω : Configuration w h) : ℝ :=
  if OrientedPivotal ω e.1 e.2 then
    if squaredRadius e.1 < squaredRadius e.2 then 1 else -1
  else 0

/-- A fixed bond must see both possible directions before the absolute
value is taken. Split its contribution equally over its two indexings. -/
def piece {w h : ℕ} (e : Vertex w h × Vertex w h) (ω : Configuration w h) : ℝ :=
  (ordered e ω + ordered e.swap ω)/2

def successful (w h : ℕ) :=
  (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)

theorem signed_sum {w h : ℕ} (ω : Configuration w h) :
    (signedCount ω : ℝ) = ∑ e, piece e ω := by
  have main : (signedCount ω : ℝ) = ∑ e, ordered e ω := by
    rw [Fintype.sum_prod_type]
    simp [signedCount,ordered]
  have rev : (∑ e, ordered (Prod.swap e) ω) = ∑ e, ordered e ω :=
    Equiv.sum_comp (Equiv.prodComm _ _) (fun e => ordered e ω)
  unfold piece
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib,rev]
  rw [← div_eq_mul_inv,add_self_div_two]
  exact main

/-- Finite first absolute moment bound for the grid. Geometry enters
through the local and exterior hypotheses. -/
theorem absolute_grid (w h : ℕ)
    (far : (Vertex w h × Vertex w h) → Configuration w h → ℝ)
    (B D : ℝ) (hb : 0 < B)
    (localBound : ∀ e, ∀ ω ∈ successful w h,
      piece e ω ≠ 0 → |(signedCount ω : ℝ) - far e ω| ≤ D) :
    ∑ ω ∈ successful w h, |(signedCount ω : ℝ)| ≤ (successful w h).card * B +
      (∑ e, |∑ ω ∈ successful w h, piece e ω * clip B (far e ω)|) +
        D / B * ∑ e, ∑ ω ∈ successful w h, |piece e ω| :=
  exterior _ _ _ _ _ hb (fun ω _ => signed_sum ω) (fun e _ => localBound e)

end PivotalRings
end
