import Proofs.Percolation.Local

open RankPin
noncomputable section
namespace RankMix

/-- Fair second moment of a function of the number of positive signs. -/
def energy (n : ℕ) (g : ℕ → ℝ) : ℝ := smooth (fun j => g j ^ 2) n 0

def diff (g : ℕ → ℝ) (i : ℕ) := (g (i+1) - g i)/2

/-- The first d coordinates reveal no information about this signed
weight until all d are read. Only ranks 0 through n are used. -/
def cancels (n d : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ j, j < d → smooth g (n+1-d) j = 0

private lemma commute (g : ℕ → ℝ) (n : ℕ) :
    smooth (avg g) n = smooth g (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smooth, ih, ← smooth]

private lemma shift_diff (g : ℕ → ℝ) (n : ℕ) :
    smooth (diff g) n = diff (smooth g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smooth, ih, smooth]
    funext j
    unfold avg diff
    ring

private lemma add (f g : ℕ → ℝ) (n i : ℕ) :
    smooth (fun j => f j + g j) n i = smooth f n i + smooth g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [smooth,avg,ih]
    ring

private lemma split (g : ℕ → ℝ) (n : ℕ) :
    energy (n+1) g = energy n (avg g) + energy n (diff g) := by
  unfold energy
  rw [← commute, ← add]
  have e : avg (fun j => g j ^ 2) = fun j => avg g j ^ 2 + diff g j ^ 2 := by
    funext i
    unfold avg diff
    ring
  rw [e]

private lemma nonneg (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    0 ≤ smooth (fun j => f j ^ 2) n i := by
  induction n generalizing i with
  | zero => exact sq_nonneg _
  | succ n ih =>
    rw [smooth,avg]
    exact div_nonneg (add_nonneg (ih i) (ih _)) (by norm_num)

lemma energy_nonneg (n : ℕ) (g : ℕ → ℝ) : 0 ≤ energy n g := nonneg n g 0

private lemma vanish (g : ℕ → ℝ) (n i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+n → g j = 0) :
    smooth (fun j => g j ^ 2) n i = 0 := by
  induction n generalizing i with
  | zero => simp [smooth,h i le_rfl (by omega)]
  | succ n ih =>
    rw [smooth,avg,ih i (fun j u v => h j u (by omega)),
        ih (i+1) (fun j u v => h j (by omega) (by omega))]
    norm_num

lemma cancel_avg {g : ℕ → ℝ} {n d : ℕ} (u : d ≤ n+1)
    (h : cancels (n+1) d g) : cancels n d (avg g) := by
  intro j hj
  rw [commute,show n+1-d+1 = n+1+1-d by omega]
  exact h j hj

lemma cancel_diff {g : ℕ → ℝ} {n d : ℕ}
    (h : cancels (n+1) (d+1) g) : cancels n d (diff g) := by
  intro j hj
  rw [shift_diff,diff,show n+1-d = n+1+1-(d+1) by omega,
    h _ (by omega),h _ (by omega)]
  norm_num

/-- A rank weight orthogonal to the first d levels loses at least
the fraction d/(n+1) of its squared norm when one sign is hidden. -/
theorem poincare (n d : ℕ) (g : ℕ → ℝ) (u : d ≤ n+1)
    (h : cancels (n+1) d g) :
    (d:ℝ) * energy (n+1) g ≤ (n+1:ℝ) * energy n (diff g) := by
  induction n generalizing d g with
  | zero =>
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simp [energy_nonneg]
    · have h0 : avg g 0 = 0 := h 0 (by decide)
      rw [split,show energy 0 (avg g) = 0 by simp [energy,smooth,h0]]
      simp
  | succ n ih =>
    by_cases v : d = n+1+1
    · subst d
      have z : energy (n+1) (avg g) = 0 := by
        apply vanish
        intro j _ hj
        have y := h j (by omega)
        rw [show n+1+1+1-(n+1+1)=1 by omega] at y
        exact y
      rw [split,z,zero_add,Nat.cast_succ,Nat.cast_succ]
    cases d with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (energy_nonneg _ _)
    | succ d =>
      have a := ih (d+1) (avg g) (by omega) (cancel_avg u h)
      have b := ih d (diff g) (by omega) (cancel_diff h)
      have eq : diff (avg g) = avg (diff g) := by
        funext j
        unfold avg diff
        ring
      rw [eq,Nat.cast_succ] at a
      rw [split,Nat.cast_succ,Nat.cast_succ,split (diff g)]
      rw [split (diff g)] at b
      linarith only [a,b]

private lemma step (n d : ℕ) (g : ℕ → ℝ) (u : d ≤ n+1)
    (h : cancels (n+1) d g) :
    energy n (avg g) ≤ ((n:ℝ)/(n+1))^d * energy (n+1) g := by
  have t := poincare n d g u h
  have ep : 0 < (n:ℝ) + 1 := by positivity
  have init : energy n (avg g) ≤ (1+d*(-1/((n:ℝ)+1))) * energy (n+1) g := by
    rw [split] at t ⊢
    field_simp
    linarith only [t]
  have z : -2 ≤ -1/((n:ℝ)+1) := by
    rw [le_div_iff₀ ep]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have rise := one_add_mul_le_pow z d
  rw [show 1 + -1/((n:ℝ)+1) = n/((n:ℝ)+1) by field_simp; ring] at rise
  exact init.trans (mul_le_mul_of_nonneg_right rise (energy_nonneg _ _))

/-- If d modes vanish, hiding s signs out of t+s leaves at most a
(t/(t+s))^d fraction of the energy. -/
theorem thin (t s d : ℕ) (g : ℕ → ℝ) (pt : 0 < t) (u : d ≤ t)
    (h : cancels (t+s) d g) :
    energy t (smooth g s) ≤ ((t:ℝ)/(t+s))^d * energy (t+s) g := by
  induction s generalizing g with
  | zero => simp [smooth,div_self (by positivity : (t:ℝ) ≠ 0)]
  | succ s ih =>
    rw [← commute]
    have ua : d ≤ t+s+1 := by omega
    have a := ih (avg g) (cancel_avg ua h)
    have b := step (t+s) d g ua h
    rw [Nat.cast_add] at b
    refine a.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
    apply le_of_eq
    rw [← mul_assoc, ← mul_pow, Nat.cast_succ,← add_assoc]
    have eq : (t:ℝ)/(t+s) * ((t+s:ℝ)/(t+s+1)) = (t:ℝ)/(t+s+1) := by field_simp
    rw [eq]
    rfl

def corr (n : ℕ) (f g : ℕ → ℝ) : ℝ := smooth (fun j => f j * g j) n 0

private lemma quadratic (f g : ℕ → ℝ) (c : ℝ) (n i : ℕ) :
    0 ≤ smooth (fun j => f j ^ 2) n i - 2*c*smooth (fun j => f j*g j) n i +
      c^2 * smooth (fun j => g j ^ 2) n i := by
  induction n generalizing i with
  | zero =>
    simp only [smooth]
    linarith only [sq_nonneg (f i - c*g i)]
  | succ n ih =>
    simp only [smooth,avg]
    linarith only [ih i,ih (i+1)]

lemma cauchy (f g : ℕ → ℝ) (n : ℕ) :
    |corr n f g| ≤ Real.sqrt (energy n f) * Real.sqrt (energy n g) := by
  have b (c : ℝ) : 0 ≤ energy n f - 2*c*corr n f g + c^2 * energy n g :=
    quadratic f g c n 0
  have p := energy_nonneg n f
  have q := energy_nonneg n g
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow, Real.sq_sqrt p,Real.sq_sqrt q]
  rcases q.eq_or_lt with e|e
  · by_cases h : corr n f g = 0
    · simp [← e,h]
    have a := b ((energy n f + 1)/(2*corr n f g))
    rw [← e,mul_zero,add_zero] at a
    have u : 2*((energy n f+1)/(2*corr n f g))*corr n f g = energy n f+1 := by field_simp
    linarith
  · have a := b (corr n f g / energy n g)
    field_simp at a
    linarith

lemma corr_add (n : ℕ) (f g v : ℕ → ℝ) : corr n (fun j => f j + g j) v =
    corr n f v + corr n g v := by
  unfold corr
  simp only [add_mul]
  exact add _ _ n 0

/-- A rank profile approximated by a query rule on t coordinates.
The rule is f, the residual profile is e. The last equality is the
deferred-decisions identity, tested against every weight v. -/
def reads (n t : ℕ) (p f e : ℕ → ℝ) : Prop :=
  ∀ v, corr n p v = corr t f (smooth v (n-t)) + corr n e v

theorem error_bound {n t d : ℕ} {p f e g : ℕ → ℝ}
    (pt : 0 < t) (dt : d ≤ t) (tn : t ≤ n)
    (read : reads n t p f e) (h : cancels n d g) :
    |corr n p g| ≤ Real.sqrt (energy t f) *
      Real.sqrt (((t:ℝ)/n)^d * energy n g) +
        Real.sqrt (energy n e) * Real.sqrt (energy n g) := by
  have z := thin t (n-t) d g pt dt (by rwa [Nat.add_sub_of_le tn])
  rw [← Nat.cast_add,Nat.add_sub_of_le tn] at z
  rw [read g]
  refine (abs_add_le _ _).trans (add_le_add ?_ (cauchy e g n))
  exact (cauchy f _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z) (Real.sqrt_nonneg _))

open Finset

/-- Fair mass of a single count, in the same normalization as smooth. -/
def mass (n r : ℕ) := smooth (fun i => if i = r then 1 else 0) n 0

private lemma point_pos (n i r : ℕ) (u : i ≤ r) (v : r ≤ i+n) :
    0 < smooth (fun j => if j = r then 1 else 0) n i := by
  have pos (s j : ℕ) : 0 ≤ smooth (fun k => if k = r then 1 else 0) s j := by
    induction s generalizing j with
    | zero => simp only [smooth]; split <;> norm_num
    | succ s ih => rw [smooth,avg]; exact div_nonneg (add_nonneg (ih j) (ih _)) (by norm_num)
  induction n generalizing i with
  | zero => simp [smooth, show i=r by omega]
  | succ n ih =>
    rw [smooth,avg]
    apply div_pos _ (by norm_num)
    by_cases h : i = r
    · exact add_pos_of_pos_of_nonneg (ih i u (by omega)) (pos n _)
    · exact add_pos_of_nonneg_of_pos (pos n _) (ih _ (by omega) (by omega))

def atom (n r : ℕ) (i : ℕ) : ℝ := if i = r then 1/mass n r else 0

lemma evaluate (n r : ℕ) (h : r ≤ n) (f : ℕ → ℝ) : corr n f (atom n r) = f r := by
  have a (k i : ℕ) : smooth (fun j => f j * atom n r j) k i =
      f r / mass n r * smooth (fun j => if j = r then 1 else 0) k i := by
    induction k generalizing i with
    | zero =>
      simp only [smooth,atom]
      split
      · subst i; ring
      · ring
    | succ k ih =>
      simp only [smooth,avg,ih]
      ring
  have b : 0 < mass n r := point_pos n 0 r (by omega) (by omega)
  exact (a n 0).trans (div_mul_cancel₀ _ b.ne')

lemma corr_sub (n : ℕ) (f g v : ℕ → ℝ) : corr n f (fun j => g j - v j) =
    corr n f g - corr n f v := by
  have a (s i : ℕ) : smooth (fun j => f j * (g j - v j)) s i =
      smooth (fun j => f j*g j) s i - smooth (fun j => f j*v j) s i := by
    induction s generalizing i with
    | zero => simp [smooth,mul_sub]
    | succ s ih => simp only [smooth,avg,ih]; ring
  exact a n 0

def stencil {α : Type} (n : ℕ) (I : Finset α) (r : α → ℕ) (b : α → ℝ) (i : ℕ) :=
  ∑ j ∈ I, b j * (atom n (r j) i - atom n (n - r j) i)

lemma stencil_eval {α : Type} (n : ℕ) (I : Finset α) (r : α → ℕ) (b : α → ℝ)
    (h : ∀ j ∈ I, r j ≤ n) (f : ℕ → ℝ) :
    corr n f (stencil n I r b) = ∑ j ∈ I, b j * (f (r j) - f (n-r j)) := by
  let g := fun j i => atom n (r j) i - atom n (n-r j) i
  have a (s i : ℕ) : smooth (fun j => f j * stencil n I r b j) s i =
      ∑ k ∈ I, b k * smooth (fun j => f j * g k j) s i := by
    induction s generalizing i with
    | zero =>
      simp only [smooth,stencil,mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm _ _ _
    | succ s ih =>
      simp only [smooth,avg,ih,← sum_add_distrib,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun k _ => by ring
  refine (a n 0).trans (sum_congr rfl fun k hk => ?_)
  change b k * corr n f (fun i => atom n (r k) i - atom n (n-r k) i) = _
  rw [corr_sub,evaluate n _ (h k hk),evaluate n _ (Nat.sub_le _ _)]

open ArrowGrid EastPins PercolationGrid

theorem signed_corr {w h : ℕ} (hm : 0 < volume w h) :
    corr (volume w h) (ratio w h) (imbalance (volume w h)) = expectedSignedCount w h := by
  let M := volume w h
  let f := fun i => ratio w h i * imbalance M i
  have ref (s i : ℕ) (u : i+s ≤ M) :
      smooth (pairScore w h) s i = (smooth f s i + smooth f s (M-(i+s)))/2 := by
    induction s generalizing i with
    | zero => simp [smooth,pairScore,f,M,mul_comm]
    | succ s ih =>
      rw [smooth,avg,ih _ (by omega),ih _ (by omega)]
      rw [show M-(i+s) = M-(i+s.succ)+1 by omega,
          show M-(i+1+s) = M-(i+s.succ) by omega]
      simp only [smooth,avg]
      ring
  have q := ref M 0 (by omega)
  rw [zero_add,Nat.sub_self,add_self_div_two] at q
  exact q.symm.trans (score_eq hm)

/-- A signed rank quadrature for the actual crossing ratio. The error
weight is the imbalance minus a weighted set of point evaluations. -/
def residual {α : Type} (n : ℕ) (I : Finset α) (r : α → ℕ) (b : α → ℝ) (i : ℕ) :=
  imbalance n i - stencil n I r b i

theorem paired_bound {α : Type} {w h t d : ℕ} (I : Finset α)
    (r : α → ℕ) (b : α → ℝ) (f e : ℕ → ℝ)
    (pt : 0 < t) (dt : d ≤ t) (tn : t ≤ volume w h) (ok : ∀ j ∈ I, r j ≤ volume w h)
    (read : reads (volume w h) t (ratio w h) f e)
    (low : cancels (volume w h) d (residual (volume w h) I r b)) :
    let M := volume w h
    let V := energy M (residual M I r b)
    |expectedSignedCount w h -
      ∑ j ∈ I, b j * (ratio w h (r j) - ratio w h (M-r j))| ≤
      Real.sqrt (energy t f) * Real.sqrt (((t:ℝ)/M)^d * V) +
        Real.sqrt (energy M e) * Real.sqrt V := by
  have v := error_bound pt dt tn read low
  unfold residual at v
  rw [corr_sub,signed_corr (pt.trans_le tn),stencil_eval _ _ _ _ ok] at v
  exact v

/-- Complexity and cancellation conditions for recovering the signed
mean within one unit. None mentions a desired sign of a crossing. -/
def valid {J : ℕ} (w h : ℕ) (r : Fin J → ℕ) (b : Fin J → ℝ) : Prop :=
  let n := volume w h
  let g := residual n univ r b
  (∀ j, r j ≤ n) ∧ (∀ j, 0 ≤ b j) ∧
    ∃ (t d : ℕ) (f e : ℕ → ℝ), 0 < t ∧ d ≤ t ∧ t ≤ n ∧
      reads n t (ratio w h) f e ∧ cancels n d g ∧
      4 * energy t f * ((t:ℝ)/n)^d * energy n g ≤ 1 ∧
      4 * energy n e * energy n g ≤ 1

private lemma half_bound {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (le : 4*x*y ≤ 1) :
    Real.sqrt x * Real.sqrt y ≤ 1/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt p,Real.sq_sqrt q]
  linarith

theorem within_one {w h J : ℕ} {r : Fin J → ℕ} {b : Fin J → ℝ} (v : valid w h r b) :
    |expectedSignedCount w h -
      ∑ j, b j * (ratio w h (r j) - ratio w h (volume w h - r j))| ≤ 1 := by
  obtain ⟨le,_,t,d,f,e,p,u,l,read,low,a,z⟩ := v
  have q := paired_bound univ r b f e p u l (fun i _ => le i) read low
  have k := energy_nonneg (volume w h) (residual (volume w h) univ r b)
  refine q.trans ?_
  have x := half_bound (energy_nonneg _ e) k z
  have y := half_bound (energy_nonneg t f)
    (mul_nonneg (by positivity : 0 ≤ ((t:ℝ)/volume w h)^d) k)
    (by rw [← mul_assoc]; exact a)
  linarith only [x,y]

open Filter in
/-- Fixed-length rank tests for the original target. The construction
of valid tests via percolation exploration is a separate argument. -/
theorem finite_test {J : ℕ}
    (r : ℕ → ℕ → Fin J → ℕ) (b : ℕ → ℕ → Fin J → ℝ)
    (ok : ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      valid w n (r w n) (b w n))
    (rise : ∀ a : ℝ, 1 ≤ a → Tendsto (fun n : ℕ =>
      let w := ⌊a * (n:ℝ)⌋₊
      ∑ j, b w n j * (ratio w n (r w n j) - ratio w n (volume w n - r w n j))) atTop atTop) :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  intro a ha mean
  have t : Tendsto mean atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [ok a ha,tendsto_atTop.1 (rise a ha) (x+1)] with n v le
    unfold mean
    dsimp only at le
    linarith only [(abs_le.mp (within_one v)).1,le]
  exact ⟨t,t.eventually (eventually_gt_atTop 0)⟩

open Filter in
/-- It suffices for one weighted pair to diverge if each of the
other finitely many weighted pairs stays bounded below. -/
theorem one_large {J : ℕ} (star : Fin J)
    (r : ℕ → ℕ → Fin J → ℕ) (b : ℕ → ℕ → Fin J → ℝ)
    (ok : ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      valid w n (r w n) (b w n))
    (floorBound : ∀ a : ℝ, 1 ≤ a → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      ∀ j, j ≠ star →
        -C ≤ b w n j * (ratio w n (r w n j) - ratio w n (volume w n - r w n j)))
    (rise : ∀ a : ℝ, 1 ≤ a → Tendsto (fun n : ℕ =>
      let w := ⌊a * (n:ℝ)⌋₊
      b w n star * (ratio w n (r w n star) - ratio w n (volume w n - r w n star))) atTop atTop) :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  apply finite_test r b ok
  intro a ha
  obtain ⟨C,c⟩ := floorBound a ha
  let I := univ.erase star
  apply tendsto_atTop.2
  intro x
  filter_upwards [c,tendsto_atTop.1 (rise a ha) (x - ∑ _j ∈ I, -C)] with n neg v
  let w := ⌊a * (n:ℝ)⌋₊
  let F := fun j => b w n j * (ratio w n (r w n j) - ratio w n (volume w n - r w n j))
  change x ≤ ∑ j, F j
  rw [← add_sum_erase univ F (mem_univ star)]
  have l : ∑ _j ∈ I, -C ≤ ∑ j ∈ I, F j :=
    sum_le_sum fun j hj => neg j (mem_erase.mp hj).1
  exact (sub_le_iff_le_add.mp v).trans (add_le_add le_rfl l)

end RankMix
end
