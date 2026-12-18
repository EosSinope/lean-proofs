import Proofs.Percolation.Arrow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Finset EastPins PercolationGrid RankPin
open scoped Classical
noncomputable section
namespace ArrowGrid

/-- A quadratic minorant, averaged by the two-point recurrence. No
measure theory is needed for the one-sided second-moment bound. -/
private theorem smooth_quadratic (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (mon : Monotone f)
    (r : ℕ) (d x : ℝ) (pd : 0 ≤ d) (gap : 2*r + d ≤ x) (s j : ℕ) :
    f r * (d^2 - (2*j + s - x)^2 - s) ≤ d^2 * smooth f s j := by
  induction s generalizing j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_zero, smooth]
    by_cases h : r ≤ j
    · calc
        _ ≤ f r * d^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (nn r)
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (mon h) (sq_nonneg _)
    · have h' : (j:ℝ) ≤ r := by exact_mod_cast (not_le.mp h).le
      have q : d ≤ x - 2*j := by linarith
      have neg : d^2 - (2*j - x)^2 ≤ 0 := by
        rw [← neg_sq (2*(j:ℝ)-x), neg_sub]
        exact sub_nonpos.mpr (pow_le_pow_left₀ pd q _)
      exact (mul_nonpos_of_nonneg_of_nonpos (nn r) neg).trans (mul_nonneg (sq_nonneg _) (nn j))
  | succ s ih =>
    have a := ih j
    have b := ih (j+1)
    simp only [smooth, avg, Nat.cast_succ] at b ⊢
    linarith only [a,b]

/-- Force k horizontal arrows east. The east count after filling the
remaining positions fairly has twice-mean M+k and four times variance M-k.
Any nondecreasing rank curve therefore gives this explicit lower bound. -/
theorem rank_bound {w h : ℕ} (mono : Monotone (rank w h)) (r k : ℕ)
    (hk : k ≤ volume w h) (d : ℝ) (hd : 0 ≤ d)
    (gap : 2*r + d ≤ (volume w h:ℝ) + k) :
    rank w h r * (d^2 - ((volume w h : ℝ) - k)) ≤ d^2 * boost w h k := by
  rw [transform w h k hk]
  have v := smooth_quadratic (rank w h) (rank_nonneg w h) mono r d _ hd gap
    (volume w h - k) k
  rw [Nat.cast_sub hk, show 2*(k:ℝ) + (volume w h - (k:ℝ)) - (volume w h + (k:ℝ)) = 0 by ring,
      zero_pow (by decide : 2 ≠ 0), sub_zero] at v
  exact v

private theorem pass_gain (M k B q d c : ℝ) (mk : 0 ≤ M) (pk : 0 ≤ k) (pd : 0 < d)
    (pc : 0 < c) (size : (1+c)*M ≤ c/2*d^2) (high : 1+c ≤ q)
    (bound : q*(d^2-(M-k)) ≤ d^2 * B) : 1 + c/2 ≤ B := by
  have large : 0 ≤ d^2 - (M-k) := by
    by_contra! less
    have x := mul_lt_mul_of_pos_left less pc
    nlinarith only [x,size, mk, mul_nonneg pc.le pk, mul_nonneg pc.le mk]
  apply le_of_mul_le_mul_left _ (pow_pos pd 2)
  have f := mul_le_mul_of_nonneg_right high large
  linarith only [size,f,bound,pk,mul_nonneg pc.le pk]

theorem rank_to_sparse {w h : ℕ} (mono : Monotone (rank w h))
    {c δ : ℝ} (hc : 0 < c) (hp : 0 < δ) (hd : 3*δ ≤ 1)
    (scale : max (1/δ) (2*(1+c)/(c*δ^2)) ≤ (volume w h:ℝ))
    {r : ℕ} (hnear : 2*r ≤ (1+δ)*(volume w h:ℝ)) (high : 1+c ≤ rank w h r) :
    ∃ k : ℕ, 0 < k ∧ k ≤ volume w h ∧
      (k:ℝ) ≤ 3*δ*volume w h ∧ 1+c/2 ≤ boost w h k := by
  let M := (volume w h : ℝ)
  have pm : 0 ≤ M := Nat.cast_nonneg _
  have one : 1 ≤ M*δ := (div_le_iff₀ hp).mp ((le_max_left _ _).trans scale)
  have big : 2*(1+c) ≤ M*(c*δ^2) :=
    (div_le_iff₀ (by positivity : 0 < c*δ^2)).mp ((le_max_right _ _).trans scale)
  let k := ⌈2*δ*M⌉₊
  have lower : 2*δ*M ≤ (k:ℝ) := Nat.le_ceil _
  have upper : (k:ℝ) < 2*δ*M + 1 := Nat.ceil_lt_add_one (by positivity)
  have uk : (k:ℝ) ≤ 3*δ*M := by linarith only [upper, one]
  have pk : (0:ℝ) < k := by linarith only [lower,one]
  have le : k ≤ volume w h := by
    have m : (k:ℝ) ≤ M := uk.trans (by simpa using mul_le_mul_of_nonneg_right hd pm)
    unfold M at m
    exact_mod_cast m
  refine ⟨k,by exact_mod_cast pk,le,uk,?_⟩
  have pd : 0 < M*δ := lt_of_lt_of_le zero_lt_one one
  have sz : (1+c)*M ≤ c/2*(M*δ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right big pm]
  change 2*r ≤ (1+δ)*M at hnear
  have gap : 2*r + M*δ ≤ M + k := by linarith only [hnear,lower]
  exact pass_gain M k _ _ _ c pm pk.le pd hc sz high (rank_bound mono r k le _ pd.le gap)

theorem volume_grows {w h : ℕ} (hw : 0 < w) : h+1 ≤ volume w h := by
  let f : Fin (h+1) → Bond w h := fun j => ((0,j),(⟨1,by omega⟩,j))
  have maps : Set.MapsTo f (↑(univ : Finset (Fin (h+1)))) (↑(east w h)) := by
    intro x _
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,?_,?_⟩
    · change Nat.dist 0 1 + Nat.dist x.val x.val = 1
      rw [Nat.dist_self]
      decide
    · exact zero_lt_one
  have inj : Function.Injective f := by
    intro a b eq
    exact congrArg (fun t : Bond w h => t.1.2) eq
  have v := card_le_card_of_injOn f maps inj.injOn
  rw [card_univ, Fintype.card_fin] at v
  exact v

theorem scale_eventually {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ (volume ⌊a * (n:ℝ)⌋₊ n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop b)] with n hn hb
  have large : n ≤ ⌊a * (n:ℝ)⌋₊ :=
    Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n))
  have g : n ≤ volume ⌊a * (n:ℝ)⌋₊ n :=
    (Nat.le_succ n).trans (volume_grows (hn.trans large))
  exact hb.trans (Nat.cast_le.mpr g)

/-- A sufficient criterion in terms of the uniform arrow-count experiment.
The second condition asks only for one rank, within a vanishing relative
distance of the center or to its left. Both premises remain open. -/
theorem rank_limit
    (shape : ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let q := rank ⌊a * (n:ℝ)⌋₊ n
      Monotone q ∧ LC q)
    (window : ∀ a : ℝ, 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      ∃ r : ℕ, r ≤ volume w n ∧ 2*r ≤ (1+δ)*(volume w n:ℝ) ∧ 1+c ≤ rank w n r) :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  apply sparse_limit
  · intro a ha
    filter_upwards [shape a ha] with n q
    intro w i j _ _ h
    exact submulti q.1 q.2 i j h
  · intro a ha
    obtain ⟨c,hc,g⟩ := window a ha
    refine ⟨Real.log (1+c/2), Real.log_pos (by linarith), ?_⟩
    intro ε hε
    let δ := min (ε/3) (1/3)
    have pos : 0 < δ := by unfold δ; positivity
    have u : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_left _ _]
    have v : 3*δ ≤ 1 := by linarith only [show δ ≤ 1/3 from min_le_right _ _]
    filter_upwards [shape a ha,g δ pos,
      scale_eventually ha (max (1/δ) (2*(1+c)/(c*δ^2)))] with n q hit large
    obtain ⟨r,_,near,rise⟩ := hit
    obtain ⟨k,pk,le,small,high⟩ := rank_to_sparse q.1 hc pos v large near rise
    refine ⟨k,pk,le,small.trans (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)),?_⟩
    rw [Real.exp_log (by linarith : 0 < 1+c/2)]
    exact high

/-- Direct experiment. A uniform r-subset is east, its complement west.
Only vertical edges depend on the input bond configuration.
Divide by the ordinary crossing probability. -/
def ratio (w h r : ℕ) : ℝ :=
  let states := (grid w h).edgeFinset.powerset
  let choices := (east w h).powersetCard (min r (volume w h))
  let cross := fun (A : Finset (Bond w h)) (ω : Configuration w h) =>
    ∃ l v : Vertex w h, l.1.val = 0 ∧ v.1.val = w ∧
      Relation.ReflTransGen (fun x y =>
        ((openGraph ω).Adj x y ∧ x.1 = y.1) ∨ (x,y) ∈ A ∨ (y,x) ∈ east w h \ A) l v
  (∑ A ∈ choices, ((states.filter (cross A)).card : ℝ)) /
    ((choices.card : ℝ) * (states.filter Crosses).card)

private theorem full_layer {α : Type} [DecidableEq α] (E : Finset α) (j : ℕ) :
    PinLayers.layer E j (E.card-j) =
      (E.powersetCard j).map
        ⟨fun A => (A,E \ A),fun _ _ h => (Prod.mk.inj h).1⟩ := by
  ext ⟨A,B⟩
  rw [PinLayers.mem,Finset.mem_map]
  constructor
  · rintro ⟨⟨a,u⟩,⟨b,v⟩,d⟩
    have sub : B ⊆ E \ A := fun x hx => Finset.mem_sdiff.mpr ⟨b hx,disjoint_right.mp d hx⟩
    have eq : B = E \ A := eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset a,u,v])
    exact ⟨A,mem_powersetCard.mpr ⟨a,u⟩,by rw [eq];rfl⟩
  · rintro ⟨K,hK,eq⟩
    change (K,E \ K) = (A,B) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨a,u⟩ := mem_powersetCard.mp hK
    exact ⟨⟨a,u⟩,⟨Finset.sdiff_subset,by rw [card_sdiff_of_subset a,u]⟩,
      disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp h).2 hx⟩

private theorem full_arcs {w h : ℕ} (ω : Configuration w h)
    (hu : ω ∈ (grid w h).edgeFinset.powerset) (A : Finset (Bond w h))
    (ha : A ⊆ east w h) :
    arcs ω A (east w h \ A) = fun x y =>
      ((openGraph ω).Adj x y ∧ x.1 = y.1) ∨ (x,y) ∈ A ∨ (y,x) ∈ east w h \ A := by
  funext x y
  have adj (ha' : (openGraph ω).Adj x y) : (grid w h).Adj x y :=
    SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hu ((SimpleGraph.fromEdgeSet_adj _).mp ha').1)
  apply propext
  unfold arcs
  constructor
  · rintro (⟨a,n,m⟩ | b)
    · rcases lt_trichotomy x.1.val y.1.val with l | e | l
      · have xy : (x,y) ∈ east w h :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,adj a,l⟩
        exact Or.inr (Or.inl (by by_contra hn; exact m (Finset.mem_sdiff.mpr ⟨xy,hn⟩)))
      · exact Or.inl ⟨a,Fin.ext e⟩
      · have yx : (y,x) ∈ east w h :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(adj a).symm,l⟩
        exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨yx,n⟩))
    · exact Or.inr b
  · rintro (⟨a,e⟩ | b)
    · refine Or.inl ⟨a,?_,?_⟩
      · intro t
        exact (not_lt.mpr (congrArg Fin.val e).le) (mem_filter.mp (ha t)).2.2
      · intro t
        exact (not_lt.mpr (congrArg Fin.val e).ge) (mem_filter.mp (Finset.mem_sdiff.mp t).1).2.2
    · exact Or.inr b

theorem rank_eq_ratio (w h : ℕ) : rank w h = ratio w h := by
  funext r
  let E := east w h
  let j := min r (volume w h)
  have changeK : volume w h - r = E.card - j := by
    change volume w h - r = volume w h - min r (volume w h)
    omega
  unfold rank mixed PinLayers.mean
  rw [changeK,full_layer,card_map,sum_map,div_div]
  unfold ratio
  refine congrArg (fun z : ℝ => z / (((E.powersetCard j).card:ℝ) * base w h)) ?_
  refine sum_congr rfl fun A ha => ?_
  change count A (E \ A) = _
  unfold count mark
  rw [← sum_boole]
  refine sum_congr rfl fun ω hw => ?_
  rw [full_arcs ω hw A (mem_powersetCard.mp ha).1]
  exact if_congr Iff.rfl rfl rfl

variable {w h : ℕ}

private def pass (A : Finset (Bond w h)) (ω : Configuration w h) (x y : Vertex w h) :=
  ((openGraph ω).Adj x y ∧ x.1 = y.1) ∨ (x,y) ∈ A ∨ (y,x) ∈ east w h \ A

private theorem column (A : Finset (Bond w h)) (x y : Vertex w h) (eq : x.1 = y.1) :
    Relation.ReflTransGen (pass A (grid w h).edgeFinset) x y := by
  let R := pass A (grid w h).edgeFinset
  let p := fun (i : ℕ) (u : i ≤ h) => ((x.1,⟨i, by omega⟩) : Vertex w h)
  let z := p 0 (Nat.zero_le _)
  have both (i : ℕ) (u : i ≤ h) :
      Relation.ReflTransGen R z (p i u) ∧ Relation.ReflTransGen R (p i u) z := by
    induction i with
    | zero => exact ⟨.refl,.refl⟩
    | succ i ih =>
      have q : i ≤ h := by omega
      have a : (grid w h).Adj (p i q) (p (i+1) u) := by
        change Nat.dist x.1.val x.1.val + Nat.dist i (i+1) = 1
        unfold Nat.dist
        omega
      have e : (openGraph (grid w h).edgeFinset).Adj (p i q) (p (i+1) u) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr a,a.ne⟩
      exact ⟨(ih q).1.tail (.inl ⟨e,rfl⟩), (ih q).2.head (.inl ⟨e.symm,rfl⟩)⟩
  have ey : y = p y.2.val (Nat.le_of_lt_succ y.2.isLt) := Prod.ext eq.symm rfl
  exact (both _ (Nat.le_of_lt_succ x.2.isLt)).2.trans
    (show Relation.ReflTransGen R z y from ey.symm ▸ (both _ (Nat.le_of_lt_succ y.2.isLt)).1)

/-- Opening all vertical bonds permits each new column to be entered at
its first visit, so a change of west arrows to east cannot hurt existence
of a witness at the larger rank. -/
private theorem extend_witness {A B : Finset (Bond w h)} (ha : A ⊆ east w h)
    (sub : A ⊆ B) {ω : Configuration w h} (cross : hit (pass A ω)) :
    hit (pass B (grid w h).edgeFinset) := by
  obtain ⟨l,r,hl,hr,path⟩ := cross
  let R := pass B (grid w h).edgeFinset
  let G := fun z => ∃ a : Vertex w h, a.1.val = 0 ∧ Relation.ReflTransGen R a z
  have visit (t) (p : Relation.ReflTransGen (pass A ω) l t) :
      ∀ z : Vertex w h, z.1.val ≤ t.1.val → G z := by
    induction p with
    | refl => exact fun z hz => ⟨z,by omega,.refl⟩
    | @tail x y _ step ih =>
      intro z hz
      by_cases q : z.1.val ≤ x.1.val
      · exact ih z q
      have e : (x,y) ∈ A := by
        rcases step with a | a | a
        · have u := congrArg Fin.val a.2
          omega
        · exact a
        · have v : y.1.val < x.1.val := (mem_filter.mp (Finset.mem_sdiff.mp a).1).2.2
          omega
      have d := (mem_filter.mp (ha e)).2.1
      change Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1 at d
      unfold Nat.dist at d
      have eq : y.1 = z.1 := Fin.ext (by omega)
      obtain ⟨a,u,v⟩ := ih x le_rfl
      exact ⟨a,u,(v.tail (.inr (.inl (sub e)))).trans (column B y z eq)⟩
  obtain ⟨a,u,v⟩ := visit r path r le_rfl
  exact ⟨a,r,u,hr,v⟩

private theorem pos_iff (i : ℕ) :
    0 < ratio w h i ↔ ∃ A ∈ (east w h).powersetCard (min i (volume w h)),
      ∃ ω ∈ (grid w h).edgeFinset.powerset, hit (pass A ω) := by
  have p : 0 < (((east w h).powersetCard (min i (volume w h))).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr (min_le_right _ _)))
  dsimp only [ratio]
  have t := base_pos w h
  unfold base at t
  rw [div_pos_iff_of_pos_right (mul_pos p t),
      sum_pos_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  simp only [Nat.cast_pos,card_pos,Finset.Nonempty,mem_filter]
  rfl

theorem support {i j : ℕ} (le : i ≤ j) (p : 0 < ratio w h i) : 0 < ratio w h j := by
  obtain ⟨A,u,ω,_,win⟩ := (pos_iff i).mp p
  obtain ⟨a,b⟩ := mem_powersetCard.mp u
  obtain ⟨B,ab,be,card⟩ := exists_subsuperset_card_eq a
    (b.le.trans (min_le_min_right _ le)) (min_le_right _ (volume w h))
  exact (pos_iff j).mpr ⟨B,mem_powersetCard.mpr ⟨be,card⟩,_,mem_powerset.mpr (Subset.rfl),
    extend_witness a ab win⟩

private theorem all_east (w h : ℕ) (ω : Configuration w h) :
    hit (pass (east w h) ω) := by
  let p := fun (i : ℕ) (u : i ≤ w) => ((⟨i, by omega⟩,0) : Vertex w h)
  have line (i : ℕ) (u : i ≤ w) :
      Relation.ReflTransGen (pass (east w h) ω) (p 0 (Nat.zero_le _)) (p i u) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have q : i ≤ w := by omega
      have a : (grid w h).Adj (p i q) (p (i+1) u) := by
        change Nat.dist i (i+1) + Nat.dist 0 0 = 1
        unfold Nat.dist
        omega
      exact (ih q).tail (.inr (.inl (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,a,Nat.lt_succ_self _⟩)))
  exact ⟨p 0 (Nat.zero_le _),p w le_rfl,rfl,rfl,line w le_rfl⟩

private theorem top_average {α : Type} [DecidableEq α] (E : Finset α)
    (f : Finset α → ℝ) (b : ℝ) (hb : 0 ≤ b) (maximal : ∀ A, f A ≤ f E) (i : ℕ) :
    let F := fun j => (∑ A ∈ E.powersetCard (min j E.card), f A) /
      (((E.powersetCard (min j E.card)).card:ℝ) * b)
    F i ≤ F E.card := by
  intro F
  let C := E.powersetCard (min i E.card)
  have p : 0 < (C.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr (min_le_right _ _)))
  unfold F
  rw [min_self,powersetCard_self,sum_singleton,card_singleton,Nat.cast_one,one_mul,
    ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ p).mpr ?_) hb
  calc
    _ ≤ ∑ _A ∈ C, f E := sum_le_sum fun A _ => maximal A
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private theorem top_prob {α β : Type} [DecidableEq α] (E : Finset α)
    (T : Finset β) (g : Finset α → β → Prop) (b : ℝ) (hb : 0 ≤ b)
    (win : ∀ ω, g E ω) (i : ℕ) :
    let F := fun j => (∑ A ∈ E.powersetCard (min j E.card), ((T.filter (g A)).card:ℝ)) /
      (((E.powersetCard (min j E.card)).card:ℝ) * b)
    F i ≤ F E.card := by
  refine top_average E (fun A => ((T.filter (g A)).card:ℝ)) b hb ?_ i
  intro A
  have eq : T.filter (g E) = T := by ext ω; simp [win]
  rw [eq]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem extreme (i : ℕ) : ratio w h i ≤ ratio w h (volume w h) := by
  let T := (grid w h).edgeFinset.powerset
  let E := east w h
  let f := fun A => ((T.filter fun ω => hit (pass A ω)).card : ℝ)
  let F := fun j => (∑ A ∈ E.powersetCard (min j E.card), f A) /
      (((E.powersetCard (min j E.card)).card:ℝ) * base w h)
  have f_eq (r : ℕ) : ratio w h r = F r := by
    have eq : volume w h = E.card := rfl
    dsimp only [ratio]
    rw [eq]
    dsimp only [F,f,T,E,base]
    refine congrArg (fun z : ℝ => z / (((E.powersetCard (min r E.card)).card:ℝ) * base w h)) ?_
    refine sum_congr rfl fun A _ => ?_
    refine congrArg (fun s : Finset (Configuration w h) => (s.card:ℝ)) ?_
    ext ω
    simp only [mem_filter]
    rfl
  rw [f_eq,f_eq,show volume w h = E.card from rfl]
  exact top_prob E T (fun A ω => hit (pass A ω)) (base w h) (base_pos w h).le (all_east w h) i

/-- There are no gaps on the positive support. A drop in a log-concave
curve would propagate to the last rank, contradicting maximality there. -/
theorem monotone_of_shape
    (lc : ∀ i, i+2 ≤ volume w h →
      ratio w h i * ratio w h (i+2) ≤ ratio w h (i+1)^2) :
    Monotone (ratio w h) := by
  apply monotone_nat_of_le_succ
  intro i
  by_contra! less
  let f := ratio w h
  let M := volume w h
  have hi : i < M := by
    by_contra! t
    have eq : f i = f (i+1) := by
      unfold f ratio
      rw [min_eq_right t, min_eq_right (t.trans (Nat.le_succ i))]
    exact less.ne eq.symm
  have nn := rank_nonneg w h (i+1)
  rw [rank_eq_ratio] at nn
  have pi : 0 < f i := nn.trans_lt less
  have decay (j : ℕ) (u : i ≤ j) (v : j < M) : f (j+1) < f j := by
    induction j, u using Nat.le_induction with
    | base => exact less
    | succ k hk ih =>
      have a := ih (by omega)
      have b : 0 < f (k+1) := support (hk.trans (Nat.le_succ k)) pi
      apply lt_of_mul_lt_mul_left _ (support hk pi).le
      exact lt_of_le_of_lt (lc k v) (by rw [sq]; exact mul_lt_mul_of_pos_right a b)
  have last : f M < f (M-1) := by
    have a := decay (M-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)] at a
  exact last.not_ge (extreme _)

theorem shape_suffices
    (lc : ∀ i, i+2 ≤ volume w h →
      ratio w h i * ratio w h (i+2) ≤ ratio w h (i+1)^2) :
    Monotone (ratio w h) ∧ RankPin.LC (ratio w h) := by
  have mon := monotone_of_shape lc
  refine ⟨mon,fun i => ?_⟩
  by_cases b : i+2 ≤ volume w h
  · exact lc i b
  have u : volume w h ≤ i+1 := by omega
  have eq : ratio w h (i+2) = ratio w h (i+1) := by
    unfold ratio
    rw [min_eq_right u,min_eq_right (u.trans (Nat.le_succ _))]
  have nn := rank_nonneg w h (i+1)
  rw [rank_eq_ratio] at nn
  rw [eq,sq]
  exact mul_le_mul_of_nonneg_right (mon (Nat.le_succ i)) nn

/-- Only the physical ranks from 0 to M enter these two hypotheses. -/
theorem ratio_limit
    (shape : ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      ∀ i, i+2 ≤ volume w n →
        ratio w n i * ratio w n (i+2) ≤ ratio w n (i+1)^2)
    (window : ∀ a : ℝ, 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      ∃ r : ℕ, r ≤ volume w n ∧ 2*r ≤ (1+δ)*(volume w n:ℝ) ∧ 1+c ≤ ratio w n r) :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  apply rank_limit
  · intro a ha
    filter_upwards [shape a ha] with n q
    simp only [rank_eq_ratio]
    exact shape_suffices q
  · simpa only [rank_eq_ratio] using window

end ArrowGrid
end
