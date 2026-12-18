import Proofs.Percolation.Window
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Finset Filter EastPins PercolationGrid RankPin
open scoped Classical
noncomputable section
namespace ArrowGrid

/-- Twice the displacement from an even split of the arrows. -/
def imbalance (M i : ℕ) : ℝ := 2*(i:ℝ) - M

private lemma first_moment (f : ℕ → ℝ) (M s j : ℕ) :
    smooth (fun i => imbalance M i * f i) (s+1) j =
      (imbalance M j + s+1) * smooth f (s+1) j +
        (s+1:ℝ) * (smooth f s (j+1) - smooth f (s+1) j) := by
  induction s generalizing j with
  | zero =>
    simp only [smooth,avg,imbalance,Nat.cast_succ,Nat.cast_zero]
    ring
  | succ s ih =>
    rw [smooth,avg,ih j,ih (j+1)]
    simp only [smooth,avg,imbalance,Nat.cast_succ]
    ring

private lemma pair_mean (f : ℕ → ℝ) (M s j : ℕ) (h : j+s ≤ M) :
    smooth (fun i => (f i + f (M-i))/2) s j =
      (smooth f s j + smooth f s (M-(j+s)))/2 := by
  induction s generalizing j with
  | zero => simp [smooth]
  | succ s ih =>
    rw [smooth,avg,ih j (by omega),ih (j+1) (by omega)]
    rw [show M-(j+s) = M-(j+s.succ)+1 by omega,
        show M-(j+1+s) = M-(j+s.succ) by omega]
    simp only [smooth,avg]
    ring

/-- At complementary ranks, only the difference in success probabilities
contributes. Each rank carries a factor of one half to avoid double counting. -/
def pairScore (w h i : ℕ) : ℝ :=
  let M := volume w h
  let f := fun j => imbalance M j * ratio w h j
  (f i + f (M-i))/2

theorem pair_formula {w h i : ℕ} (hi : i ≤ volume w h) :
    pairScore w h i = imbalance (volume w h) i *
      (ratio w h i - ratio w h (volume w h - i)) / 2 := by
  simp only [pairScore,imbalance,Nat.cast_sub hi]
  ring

theorem score_eq {w h : ℕ} (hm : 0 < volume w h) :
    smooth (pairScore w h) (volume w h) 0 = expectedSignedCount w h := by
  have hp := base_pos w h
  unfold base at hp
  rw [← single_pin hm (Nat.cast_pos.mp hp),transform w h 1 hm]
  unfold pairScore
  rw [pair_mean _ _ _ _ (by omega)]
  simp only [zero_add,Nat.sub_self,add_self_div_two,← rank_eq_ratio]
  have z := first_moment (rank w h) (volume w h) (volume w h - 1) 0
  rw [Nat.sub_add_cancel hm,center,Nat.cast_sub hm, Nat.cast_one] at z
  simp only [imbalance,Nat.cast_zero,zero_add] at z ⊢
  linarith only [z]

open Real in
private lemma envelope (M : ℕ) (t : ℝ) (s j : ℕ) :
    smooth (fun i => exp (t * imbalance M i)) s j ≤
      exp (t * (imbalance M j + s) + s * t^2/2) := by
  induction s generalizing j with
  | zero => simp [smooth]
  | succ s ih =>
    let b := t * (imbalance M j + s + 1) + s * t^2/2
    rw [smooth, avg]
    calc
      _ ≤ (exp (t * (imbalance M j + s) + s * t^2/2) +
           exp (t * (imbalance M (j+1) + s) + s * t^2/2))/2 :=
        div_le_div_of_nonneg_right (add_le_add (ih j) (ih (j+1))) (by norm_num)
      _ = exp b * cosh t := by
        rw [Real.cosh_eq, ← mul_div_assoc,mul_add (exp b), ← exp_add, ← exp_add,add_comm]
        simp only [b,imbalance,Nat.cast_succ]
        ring_nf
      _ ≤ exp b * exp (t^2/2) := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (exp_pos _).le
      _ = _ := by rw [← exp_add,Nat.cast_succ]; unfold b; ring_nf

private lemma sandwich {f g p q : ℕ → ℝ} (M : ℕ) (c : ℝ)
    (bound : ∀ i, i ≤ M → |f i - g i| ≤ c * (p i + q i))
    (s j : ℕ) (hs : j+s ≤ M) :
    |smooth f s j - smooth g s j| ≤ c * (smooth p s j + smooth q s j) := by
  induction s generalizing j with
  | zero => exact bound j hs
  | succ s ih =>
    have u := abs_le.mp (ih j (by omega))
    have v := abs_le.mp (ih (j+1) (by omega))
    simp only [smooth,avg]
    apply abs_le.mpr
    constructor <;> linarith only [u.1,u.2,v.1,v.2]

private lemma nonneg_ratio (w h i : ℕ) : 0 ≤ ratio w h i := by
  rw [← rank_eq_ratio]
  exact rank_nonneg _ _ _

private lemma abs_score {w h i : ℕ} (hi : i ≤ volume w h) :
    |pairScore w h i| ≤ (volume w h:ℝ) * ratio w h (volume w h)/2 := by
  rw [pair_formula hi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  have z : |imbalance (volume w h) i| ≤ volume w h := by
    have le : (i:ℝ) ≤ volume w h := by exact_mod_cast hi
    unfold imbalance
    rw [abs_le]
    constructor <;> linarith
  have b : |ratio w h i - ratio w h (volume w h-i)| ≤ ratio w h (volume w h) :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (nonneg_ratio _ _ _)).trans (extreme i),
      (sub_le_self _ (nonneg_ratio _ _ _)).trans (extreme _)⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul z b (abs_nonneg _) (Nat.cast_nonneg _)) (by norm_num)

/-- Discard everything outside the central band of half-width R/2 in rank. -/
def central (w h : ℕ) (R : ℝ) : ℝ :=
  smooth (fun i => if |imbalance (volume w h) i| ≤ R then pairScore w h i else 0)
    (volume w h) 0

open Real in
private lemma majorize (x z K R t : ℝ) (h : |x| ≤ K/2) (ht : 0 ≤ t) :
    |x - (if |z| ≤ R then x else 0)| ≤
      (K/2 / exp (t*R)) * (exp (t*z) + exp (-t*z)) := by
  have hk : 0 ≤ K/2 := (abs_nonneg _).trans h
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg (div_nonneg hk (exp_pos _).le) (by positivity)
  · rename_i hz
    rw [sub_zero]
    have le : exp (t*R) ≤ exp (t*z) + exp (-t*z) := by
      have v := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hz) ht)
      rcases le_total 0 z with p | p
      · rw [abs_of_nonneg p] at v
        exact v.trans (le_add_of_nonneg_right (exp_pos _).le)
      · rw [abs_of_nonpos p, mul_neg,← neg_mul] at v
        exact v.trans (le_add_of_nonneg_left (exp_pos _).le)
    exact h.trans (by
      conv_lhs => rw [← div_mul_cancel₀ (K/2) (exp_pos (t*R)).ne']
      exact mul_le_mul_of_nonneg_left le (div_nonneg hk (exp_pos _).le))

open Real in
/-- Uniform two-sided tail estimate. No sign or shape assumption on any
of the terms, including the omitted pairs. -/
theorem tail {w h : ℕ} (hm : 0 < volume w h) {R : ℝ} (hR : 0 ≤ R) :
    let M := volume w h
    |expectedSignedCount w h - central w h R| ≤
      M * ratio w h M / exp (R^2 / (2*M)) := by
  intro M
  have pm : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  let t := R/(M:ℝ)
  let K := (M:ℝ)*ratio w h M
  have pk : 0 ≤ K := mul_nonneg pm.le (nonneg_ratio _ _ _)
  let g := fun i => if |imbalance M i| ≤ R then pairScore w h i else 0
  let f := fun (y : ℝ) (i : ℕ) => exp (y * imbalance M i)
  have bd (i) (hi : i ≤ M) :
      |pairScore w h i - g i| ≤ (K/2/exp (t*R)) * (f t i + f (-t) i) :=
    majorize _ _ _ _ t (abs_score hi) (div_nonneg hR pm.le)
  have mgf (y : ℝ) : smooth (f y) M 0 ≤ exp (M*y^2/2) := by
    simpa only [imbalance,Nat.cast_zero,mul_zero,zero_sub,neg_add_cancel,zero_add,f] using
      envelope M y M 0
  have z := mgf (-t)
  rw [neg_sq] at z
  rw [← score_eq hm]
  refine (sandwich M _ bd M 0 (by omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (mgf t) z) (by positivity)).trans ?_
  have eq : t*R = (M:ℝ)*t^2/2 + R^2 / (2*M) := by
    unfold t
    field_simp
    ring
  rw [eq,exp_add]
  change K / 2 / _ * _ ≤ K / _
  apply le_of_eq
  field_simp
  ring

/-- An explicit cutoff. The normalized rank at M is the reciprocal of
the ordinary crossing probability. -/
def cutoff (w h : ℕ) : ℝ :=
  let M := volume w h
  Real.sqrt (2*M * Real.log (1 + (M:ℝ)^2 * ratio w h M))

private theorem exp_cost {w h : ℕ} (hm : 0 < volume w h) :
    (volume w h:ℝ) * ratio w h (volume w h) /
      Real.exp (cutoff w h ^ 2 / (2*volume w h)) ≤ 1/(volume w h:ℝ) := by
  have p : 0 < (volume w h:ℝ) := Nat.cast_pos.mpr hm
  have nn := nonneg_ratio w h (volume w h)
  let B := (volume w h:ℝ)^2 * ratio w h (volume w h)
  have nb : 0 ≤ B := by unfold B; positivity
  have lg : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  have eq : cutoff w h ^ 2 / (2*volume w h) = Real.log (1+B) := by
    change (Real.sqrt (2*volume w h * Real.log (1+B)))^2 / _ = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rw [eq,Real.exp_log (by linarith : 0 < 1+B)]
  apply (div_le_div_iff₀ (by linarith : 0 < 1+B) p).mpr
  unfold B
  linarith

theorem localization {w h : ℕ} (hm : 0 < volume w h) :
    |expectedSignedCount w h - central w h (cutoff w h)| ≤ 1/(volume w h:ℝ) :=
  (tail hm (R := cutoff w h) (Real.sqrt_nonneg _)).trans (exp_cost hm)

private lemma pin_row_count (w h : ℕ) :
    (grid w h).edgeFinset.powerset.card ≤
      2^w * ((grid w h).edgeFinset.powerset.filter Crosses).card := by
  let V := (grid w h).edgeFinset
  let p := fun (i : ℕ) (u : i ≤ w) => ((⟨i, by omega⟩,0) : Vertex w h)
  let e := fun i : Fin w => s(p i.val (by omega),p (i.val+1) (by omega))
  let row := univ.image e
  have sm : row.card ≤ w := card_image_le.trans (by simp)
  have sub : row ⊆ V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply SimpleGraph.mem_edgeFinset.mpr
    change Nat.dist i.val (i.val+1) + Nat.dist 0 0 = 1
    unfold Nat.dist
    omega
  have good (A : Configuration w h) (sA : row ⊆ A) : Crosses A := by
    have line (i : ℕ) (u : i ≤ w) :
        (openGraph A).Reachable (p 0 (Nat.zero_le _)) (p i u) := by
      induction i with
      | zero => exact .rfl
      | succ i ih =>
        have q : i ≤ w := by omega
        have m : s(p i q,p (i+1) u) ∈ row :=
          mem_image.mpr ⟨⟨i,by omega⟩,mem_univ _,rfl⟩
        have a : (grid w h).Adj (p i q) (p (i+1) u) :=
          SimpleGraph.mem_edgeFinset.mp (sub m)
        have edge : (openGraph A).Adj (p i q) (p (i+1) u) :=
          (SimpleGraph.fromEdgeSet_adj _).mpr ⟨sA m,a.ne⟩
        exact (ih q).trans edge.reachable
    exact ⟨_,_,rfl,rfl,line w le_rfl⟩
  let f := fun A : Configuration w h => (A ∩ row,A ∪ row)
  have maps : Set.MapsTo f (↑V.powerset)
      (↑(row.powerset ×ˢ (V.powerset.filter Crosses))) := by
    intro A a
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_filter.mpr ⟨?_,?_⟩⟩
    · exact mem_powerset.mpr (union_subset (mem_powerset.mp a) sub)
    · exact good _ subset_union_right
  have inj : Function.Injective f := by
    intro a b x
    obtain ⟨i,u⟩ := Prod.mk.inj x
    ext z
    by_cases hz : z ∈ row
    · simpa [hz] using (show z ∈ a ∩ row ↔ z ∈ b ∩ row by rw [i])
    · simpa [hz] using (show z ∈ a ∪ row ↔ z ∈ b ∪ row by rw [u])
  have b := card_le_card_of_injOn f maps inj.injOn
  rw [card_product,card_powerset row] at b
  exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) sm))

theorem ratio_le (w h i : ℕ) : ratio w h i ≤ (2:ℝ)^w := by
  let E := east w h
  let T := (grid w h).edgeFinset.powerset
  let C := E.powersetCard (min i (volume w h))
  have p : 0 < (C.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr (min_le_right _ _)))
  have count : (T.card : ℝ) ≤ (2:ℝ)^w * base w h := by
    unfold T base
    exact_mod_cast pin_row_count w h
  have pos := mul_pos p (base_pos w h)
  dsimp only [ratio]
  refine (div_le_iff₀ pos).mpr ?_
  calc
    _ ≤ ∑ _A ∈ C, ((2:ℝ)^w * base w h) := by
      exact sum_le_sum fun A _ => (Nat.cast_le.mpr (card_filter_le _ _)).trans count
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem volume_eq (w h : ℕ) : volume w h = w * (h+1) := by
  let f := fun u : Fin w × Fin (h+1) =>
    (((⟨u.1.val,by omega⟩,u.2),(⟨u.1.val+1,by omega⟩,u.2)) : Bond w h)
  have im : east w h = univ.image f := by
    ext ⟨x,y⟩
    constructor
    · intro u
      obtain ⟨_,d,t⟩ := mem_filter.mp u
      change Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1 at d
      change x.1.val < y.1.val at t
      unfold Nat.dist at d
      refine mem_image.mpr ⟨(⟨x.1.val,by omega⟩,x.2),mem_univ _,?_⟩
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · change x.1.val + 1 = y.1.val
        omega
      · change x.2.val = y.2.val
        omega
    · intro u
      obtain ⟨a,_,eq⟩ := mem_image.mp u
      change (x,y) ∈ east w h
      rw [← eq]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,?_,Nat.lt_succ_self _⟩
      change Nat.dist a.1.val (a.1.val+1) + Nat.dist a.2.val a.2.val = 1
      unfold Nat.dist
      omega
  have inj : Function.Injective f := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg (fun t : Bond w h => t.1.1.val) he))
      (congrArg (fun t : Bond w h => t.1.2) he)
  change (east w h).card = _
  rw [im,card_image_of_injective _ inj,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

open Real in
/-- The window provably occupies a vanishing fraction of the available
ranks, without using any percolation crossing estimates. -/
theorem cutoff_size {w h : ℕ} (hw : 0 < w) (ha : h ≤ w) :
    cutoff w h ^ 2 * (h+1:ℝ) ≤ 12 * (volume w h:ℝ)^2 := by
  let M := (volume w h:ℝ)
  let Q := ratio w h (volume w h)
  have nn : 0 ≤ Q := nonneg_ratio _ _ _
  have mp : M = w*(h+1:ℝ) := by unfold M; rw [volume_eq]; push_cast; rfl
  have pm : 0 < M := by rw [mp]; positivity
  have aw : (h:ℝ) ≤ w := by exact_mod_cast ha
  have ow : (1:ℝ) ≤ w := by exact_mod_cast hw
  have a : M ≤ exp (2*w) := by
    rw [mp,two_mul,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp (w:ℝ)]) (by linarith [add_one_le_exp (w:ℝ)])
      (by positivity) (exp_pos _).le
  have b : Q ≤ exp w := by
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have z := (ratio_le w h (volume w h)).trans (pow_le_pow_left₀ (by norm_num) e w)
    rwa [← exp_nat_mul,mul_one] at z
  have low : 1 ≤ 1 + M^2 * Q := by exact le_add_of_nonneg_right (by positivity)
  have high : 1 + M^2 * Q ≤ exp (6*w) := by
    have c := mul_le_mul (pow_le_pow_left₀ pm.le a 2) b nn (by positivity)
    rw [sq (exp (2*w)),← exp_add,← exp_add] at c
    have d := exp_pos (2*(w:ℝ)+2*w+w)
    have t : 1 ≤ exp (2*(w:ℝ)+2*w+w) := one_le_exp (by positivity)
    rw [show 6*(w:ℝ) = (2*w+2*w+w) + w by ring,exp_add]
    have f := mul_le_mul_of_nonneg_left (add_one_le_exp (w:ℝ)) d.le
    have g := mul_le_mul_of_nonneg_left ow d.le
    nlinarith only [c,t,f,g]
  have lg := (log_le_iff_le_exp (zero_lt_one.trans_le low)).mpr high
  change (√(2*M*log (1+M^2*Q)))^2 * _ ≤ _
  rw [sq_sqrt (mul_nonneg (by positivity) (log_nonneg low))]
  calc
    _ ≤ 2*M*(6*w)*(h+1:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lg (by positivity)) (by positivity)
    _ = 12*M^2 := by rw [mp]; ring

/-- The two formulations are equivalent, even if the estimates concerning
log-concavity or a gain at one rank turn out to fail. -/
theorem central_iff (a : ℝ) (ha : 1 ≤ a) :
    let w := fun n : ℕ => ⌊a * (n:ℝ)⌋₊
    let mean := fun n => expectedSignedCount (w n) n
    let part := fun n => central (w n) n (cutoff (w n) n)
    (Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n)) ↔
      Tendsto part atTop atTop := by
  intro w mean part
  have close : ∀ᶠ n in atTop, |mean n - part n| ≤ 1 := by
    filter_upwards [scale_eventually ha 1] with n big
    have hm : 0 < volume (w n) n := Nat.cast_pos.mp (zero_lt_one.trans_le big)
    exact (localization hm).trans (one_div_le_one_div_of_le zero_lt_one big |>.trans_eq (by norm_num))
  constructor
  · intro l
    apply tendsto_atTop.2
    intro b
    filter_upwards [close,tendsto_atTop.1 l.1 (b+1)] with n e v
    linarith only [(abs_le.mp e).2,v]
  · intro l
    have t : Tendsto mean atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [close,tendsto_atTop.1 l (b+1)] with n e v
      linarith only [(abs_le.mp e).1,v]
    exact ⟨t,t.eventually (eventually_gt_atTop 0)⟩

/-- Averaging a quartic against a sum of s independent random signs. -/
private def poly (M z s : ℝ) :=
  -(z^4 + 6*s*z^2 + 3*s^2 - 2*s) + (37/4)*M*(z^2+s) - (9/4)*M^2

private lemma poly_step (M z s : ℝ) :
    poly M z (s+1) = (poly M (z-1) s + poly M (z+1) s)/2 := by
  unfold poly
  ring

private lemma mass_bound (M : ℕ) (f : ℕ → ℝ) (G C : ℝ)
    (low : ∀ i, i ≤ M →
      G * poly M (imbalance M i) 0 ≤ 20 * (M:ℝ)^2 * (f i + C))
    (s j : ℕ) (v : j+s ≤ M) :
    G * poly M (imbalance M j + s) s ≤ 20 * (M:ℝ)^2 * (smooth f s j + C) := by
  induction s generalizing j with
  | zero => simpa [smooth] using low j v
  | succ s ih =>
    have u := ih j (by omega)
    have t := ih (j+1) (by omega)
    rw [Nat.cast_succ,poly_step, smooth,avg]
    rw [show imbalance M j + (↑s + 1) - 1 = imbalance M j + s by ring,
      show imbalance M j + (↑s + 1) + 1 = imbalance M (j+1) + s by
        unfold imbalance; rw [Nat.cast_succ]; ring]
    linarith only [u,t]

/-- At least one fifth of the fair mass sits between half and three
standard deviations. This estimate allows a bounded loss C elsewhere. -/
theorem band_gain {M : ℕ} (hm : 0 < M) (f : ℕ → ℝ) {G C : ℝ} (hg : 0 ≤ G)
    (guard : ∀ i, i ≤ M → -C ≤ f i)
    (gain : ∀ i, i ≤ M → (M:ℝ)/4 ≤ imbalance M i ^ 2 →
      imbalance M i ^ 2 ≤ 9*M → G - C ≤ f i) :
    G/5 - C ≤ smooth f M 0 := by
  have pm : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have low (i : ℕ) (hi : i ≤ M) :
      G * poly M (imbalance M i) 0 ≤ 20 * (M:ℝ)^2 * (f i + C) := by
    let x := imbalance M i ^ 2
    have eq : poly M (imbalance M i) 0 = (x - M/4)*(9*M-x) := by
      unfold poly x
      ring
    rw [eq]
    by_cases ok : (M:ℝ)/4 ≤ x ∧ x ≤ 9*M
    · have maxp : (x - M/4)*(9*M-x) ≤ 20*(M:ℝ)^2 := by
        nlinarith only [sq_nonneg (x - 37*M/8),sq_nonneg (M:ℝ)]
      exact (mul_le_mul_of_nonneg_left maxp hg).trans (by
        rw [mul_comm G]
        exact mul_le_mul_of_nonneg_left (by linarith only [gain i hi ok.1 ok.2]) (by positivity))
    have np : (x - M/4)*(9*M-x) ≤ 0 := by
      rw [not_and_or] at ok
      rcases ok with a | b
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos hg np).trans
      (mul_nonneg (by positivity) (by linarith only [guard i hi]))
  have q := mass_bound M f G C low M 0 (by omega)
  simp only [imbalance,Nat.cast_zero,mul_zero,zero_sub,neg_add_cancel,poly] at q
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)^2 by positivity)
  linarith only [q,mul_nonneg hg pm.le]

/-- Only one local comparison is needed. A uniform positive advantage on
the band can coexist with bounded negative contributions nearer the center
or farther out. The two tails are unrestricted. -/
theorem band_estimate {w h : ℕ} (hm : 0 < volume w h) {G C : ℝ} (hg : 0 ≤ G) (hc : 0 ≤ C)
    (guard : ∀ i, i ≤ volume w h → |imbalance (volume w h) i| ≤
      max (cutoff w h) (Real.sqrt (9 * volume w h)) → -C ≤ pairScore w h i)
    (gain : ∀ i, i ≤ volume w h → (volume w h:ℝ)/4 ≤ imbalance (volume w h) i ^ 2 →
      imbalance (volume w h) i ^ 2 ≤ 9 * volume w h → G - C ≤ pairScore w h i) :
    G/5 - C - 1/(volume w h:ℝ) ≤ expectedSignedCount w h := by
  let M := volume w h
  let R := max (cutoff w h) (Real.sqrt (9 * M))
  have p : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have g : G/5 - C ≤ central w h R := by
    unfold central
    apply band_gain hm _ hg
    · intro i hi
      split
      · exact guard i hi (by assumption)
      · exact neg_nonpos.mpr hc
    · intro i hi small big
      have le : |imbalance M i| ≤ R := by
        apply le_trans _ (le_max_right _ _)
        rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
        exact big
      rw [if_pos le]
      exact gain i hi small big
  have err : |expectedSignedCount w h - central w h R| ≤ 1/(M:ℝ) := by
    have r : 0 ≤ cutoff w h := Real.sqrt_nonneg _
    have b : cutoff w h ≤ R := le_max_left _ _
    have inc := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ r b 2) (by positivity : 0 ≤ 2*(M:ℝ)))
    have u := nonneg_ratio w h M
    exact (tail hm (r.trans b)).trans
      ((div_le_div_of_nonneg_left (mul_nonneg p.le u) (Real.exp_pos _) inc).trans (exp_cost hm))
  linarith only [g,(abs_le.mp err).1]

/-- A sufficient condition involving only paired ranks. On the inner band
ask for a growing positive score. In the rest of the window losses up to
one tenth that size are allowed. There is no global shape assumption. -/
theorem local_limit
    (compare : ∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      let M := volume w n
      ∀ i, i ≤ M → |imbalance M i| ≤ max (cutoff w n) (Real.sqrt (9*M)) →
        (if (M:ℝ)/4 ≤ imbalance M i ^ 2 ∧ imbalance M i ^ 2 ≤ 9*M then b else -b/10)
          ≤ pairScore w n i) :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  intro a ha mean
  have t : Tendsto mean atTop atTop := by
    apply tendsto_atTop.2
    intro x
    let b := 10*(|x|+1)
    have pb : 0 < b := by unfold b; positivity
    filter_upwards [compare a ha b pb,scale_eventually ha 1] with n v size
    let w := ⌊a * (n:ℝ)⌋₊
    let M := volume w n
    have hm : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le size)
    have z : b/5 - b/10 - 1/(M:ℝ) ≤ mean n := by
      apply band_estimate hm pb.le (by positivity)
      · intro i hi le
        have q := v i hi le
        split at q <;> linarith
      · intro i hi low high
        have le : |imbalance M i| ≤ Real.sqrt (9*M) := by
          rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
          exact high
        have q := v i hi (le.trans (le_max_right _ _))
        rw [if_pos ⟨low,high⟩] at q
        linarith
    have sml : 1/(M:ℝ) ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one size).trans_eq (by norm_num)
    unfold b at z
    linarith only [z,sml,le_abs_self x]
  exact ⟨t,t.eventually (eventually_gt_atTop 0)⟩

end ArrowGrid
end
