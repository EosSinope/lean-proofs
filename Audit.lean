import Proofs
import Lean.Util.CollectAxioms

/-!
These statements spell out the targets separately from the proof files.
Failure to match a type or an unexpected axiom stops verification.
-/

namespace Audit

theorem triangleFree :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, A i i ≠ 0) →
      (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) →
      n ^ 2 ≤ A.rank ^ 3) :=
  TriangleFree.counterexample

def hurwitzClaim : Prop :=
  let negEuler := fun (g n : ℕ) => 2 * g + n - 2
  let negOrbEuler := fun (u v : ℕ) (l : List ℕ) =>
    (2 * u + v : ℚ) - 2 + (l.map fun d : ℕ => (1 : ℚ) - (d : ℚ)⁻¹).sum
  let SatisfiesRH := fun g n N u v l =>
    (2 * (g : ℕ) + (n : ℕ) : ℚ) - 2 = ((N : ℕ) : ℚ) * negOrbEuler u v l
  (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n) ∧
    (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      1 ≤ n' →
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms ∧ N ≤ 6 * negEuler g n) ∧
    ((negOrbEuler 0 0 [2, 3, 7] = 1 / 42 ∧ SatisfiesRH 3 0 168 0 0 [2, 3, 7]) ∧
     (negOrbEuler 0 1 [2, 3] = 1 / 6 ∧
       SatisfiesRH 0 3 6 0 1 [2, 3] ∧
       SatisfiesRH 1 1 6 0 1 [2, 3]) ∧
     (∀ (g n N N_ext g' n' : ℕ) (ms : List ℕ),
       2 < 2 * g + n →
       (∀ m ∈ ms, 2 ≤ m) →
       SatisfiesRH g n N g' n' ms →
       N_ext ≤ 2 * N →
       N_ext ≤ 84 * negEuler g n) ∧
     42 * negEuler 3 0 < 2 * 168) ∧
    (∀ (g N g' : ℕ) (ms ds : List ℕ),
      (∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) →
      (SatisfiesRH g 0 N g' 0 (ms ++ ds) ↔
        SatisfiesRH g ((ds.map (fun d => N / d)).sum) N g' ds.length ms))

theorem hurwitz : hurwitzClaim := Hurwitz.sharpBounds

theorem closedGap (g n : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < Hurwitz.negOrbEuler g n ms) :
    1/24 ≤ Hurwitz.negOrbEuler g n ms ∨
      (g = 0 ∧ n = 0 ∧ ms.Perm [2,3,7] ∧ Hurwitz.negOrbEuler g n ms = 1/42) :=
  Hurwitz.closedGap g n ms hm hp

theorem puncturedGap (g n : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < Hurwitz.negOrbEuler g n ms) (hn : 1 ≤ n) :
    1/4 ≤ Hurwitz.negOrbEuler g n ms ∨
      (g = 0 ∧ n = 1 ∧ ms.Perm [2,3] ∧ Hurwitz.negOrbEuler g n ms = 1/6) :=
  Hurwitz.puncturedGap g n ms hm hp hn

namespace Percolation
open Finset PercolationGrid
open scoped Classical
noncomputable section

def TerminalPair {w h : ℕ} (state : Configuration w h) (u v : Vertex w h) : Prop :=
  (grid w h).Adj u v ∧ ¬ Crosses state ∧
  (∃ start : Vertex w h, start.1.val = 0 ∧ (openGraph state).Reachable start u) ∧
  (∃ stop : Vertex w h, stop.1.val = w ∧ (openGraph state).Reachable v stop)

def pairClaim : Prop :=
  ∀ w h : ℕ,
    let samples := (grid w h).edgeFinset.powerset
    let contacts := fun u v : Vertex w h =>
      (samples.filter fun state => TerminalPair state u v).card
    expectedSignedCount w h =
      ((∑ u, ∑ v, if squaredRadius u < squaredRadius v then
        ((contacts u v : ℤ) - contacts v u) else 0 : ℤ) : ℝ) /
          (samples.filter Crosses).card

def extremalClaim : Prop :=
  ∀ {w h : ℕ} {ω : Configuration w h},
    2 ≤ w → 1 ≤ h → ω ⊆ (grid w h).edgeFinset → Crosses ω →
    let s : ℤ := ∑ x : Fin w, ∑ y : Fin (h+1),
      ((if OrientedPivotal ω (x.castSucc,y) (x.succ,y) then 1 else 0) -
      (if OrientedPivotal ω (x.succ,y) (x.castSucc,y) then 1 else 0));
    - ((w - 2 : ℕ) : ℤ) * (((h - 1) / 3 : ℕ) : ℤ) ≤ s ∧
    s ≤ (w : ℤ) + ((w - 2 : ℕ) : ℤ) * ((h / 3 : ℕ) : ℤ)

theorem cutBound : extremalClaim := @PercolationExtrema.extrema

theorem pairIdentity : pairClaim := SignedContacts.radial

def admits {w h : ℕ} (state : Configuration w h)
    (extra : Finset (Vertex w h × Vertex w h)) : Prop :=
  ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
    Relation.ReflTransGen (fun u v => (openGraph state).Adj u v ∨ (u,v) ∈ extra) l r

def addedCount (w h : ℕ) (forward : Vertex w h → Vertex w h → Prop) (t : ℝ) : ℝ :=
  let arrows := (univ ×ˢ univ).filter fun (x : Vertex w h × Vertex w h) =>
    (grid w h).Adj x.1 x.2 ∧ forward x.1 x.2
  ∑ state ∈ (grid w h).edgeFinset.powerset, ∑ extra ∈ arrows.powerset,
    t ^ extra.card * (1 - t) ^ (arrows.card - extra.card) *
      (if ¬ Crosses state ∧ admits state extra then (1:ℝ) else 0)

def responseClaim : Prop :=
  ∀ w h : ℕ, HasDerivAt
    (fun p : ℝ =>
      (addedCount w h (fun x y => squaredRadius x < squaredRadius y) p -
       addedCount w h (fun x y => squaredRadius y < squaredRadius x) p) /
        ((grid w h).edgeFinset.powerset.filter Crosses).card)
    (expectedSignedCount w h) 0

theorem derivative : responseClaim := DirectedResponse.response_slope

open Filter

def pinSet (w h : ℕ) :=
  (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter (fun xy =>
    (grid w h).Adj xy.1 xy.2 ∧ xy.1.1.val < xy.2.1.val)

def amplification (w h k : ℕ) : ℝ :=
  let samples := (grid w h).edgeFinset.powerset
  let choices := (pinSet w h).powersetCard k
  let passes := fun (S : Finset (Vertex w h × Vertex w h)) (A : Configuration w h) =>
    ∃ x y : Vertex w h, x.1.val = 0 ∧ y.1.val = w ∧
      Relation.ReflTransGen (fun u v =>
        ((openGraph A).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) x y
  (∑ S ∈ choices, ((samples.filter (passes S)).card : ℝ)) /
    ((choices.card : ℝ) * (samples.filter Crosses).card)

def sparseClaim : Prop :=
  (∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
    let w := ⌊a * (n : ℝ)⌋₊
    ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ (pinSet w n).card →
      amplification w n (i+j) ≤ amplification w n i * amplification w n j) →
  (∀ a : ℝ, 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let w := ⌊a * (n : ℝ)⌋₊
    ∃ k : ℕ, 0 < k ∧ k ≤ (pinSet w n).card ∧ (k : ℝ) ≤ ε * (pinSet w n).card ∧
      Real.exp c ≤ amplification w n k) →
  ∀ a : ℝ, 1 ≤ a →
    let f := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
    Tendsto f atTop atTop ∧ (∀ᶠ n in atTop, 0 < f n)

theorem sparse : sparseClaim := EastPins.sparse_limit


def horizontalSet (w h : ℕ) :=
  (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter (fun xy =>
    (grid w h).Adj xy.1 xy.2 ∧ xy.1.1.val < xy.2.1.val)

def fixedCount (w h r : ℕ) : ℝ :=
  let samples := (grid w h).edgeFinset.powerset
  let E := horizontalSet w h
  let runs := E.powersetCard (min r E.card)
  let succeeds := fun (S : Finset (Vertex w h × Vertex w h)) (ω : Configuration w h) =>
    ∃ x y : Vertex w h, x.1.val = 0 ∧ y.1.val = w ∧
      Relation.ReflTransGen (fun u v =>
        ((openGraph ω).Adj u v ∧ u.1 = v.1) ∨ (u,v) ∈ S ∨ (v,u) ∈ E \ S) x y
  (∑ A ∈ runs, ((samples.filter (succeeds A)).card : ℝ)) /
    ((runs.card : ℝ) * (samples.filter Crosses).card)

def rankClaim : Prop :=
  (∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
    let w := ⌊a * (n : ℝ)⌋₊
    ∀ i, i+2 ≤ (horizontalSet w n).card →
      fixedCount w n i * fixedCount w n (i+2) ≤ fixedCount w n (i+1)^2) →
  (∀ a : ℝ, 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let w := ⌊a * (n : ℝ)⌋₊
    ∃ r : ℕ, r ≤ (horizontalSet w n).card ∧ 2*r ≤ (1+δ)*((horizontalSet w n).card:ℝ) ∧
      1+c ≤ fixedCount w n r) →
  ∀ a : ℝ, 1 ≤ a →
    let f := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
    Tendsto f atTop atTop ∧ (∀ᶠ n in atTop, 0 < f n)

theorem rankTransfer : rankClaim := ArrowGrid.ratio_limit

def localClaim : Prop :=
  (∀ a : ℝ, 1 ≤ a → ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop,
    let w := ⌊a * (n:ℝ)⌋₊
    let m := (horizontalSet w n).card
    let q := fixedCount w n
    let radius := Real.sqrt (2*m*Real.log (1+(m:ℝ)^2*q m))
    ∀ i, i ≤ m → |2*(i:ℝ)-m| ≤ max radius (Real.sqrt (9*m)) →
      (if (m:ℝ)/4 ≤ (2*(i:ℝ)-m)^2 ∧ (2*(i:ℝ)-m)^2 ≤ 9*m then b else -b/10)
        ≤ ((2*(i:ℝ)-m)*q i + (2*((m-i:ℕ):ℝ)-m)*q (m-i))/2) →
  ∀ a : ℝ, 1 ≤ a →
    let f := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
    Tendsto f atTop atTop ∧ (∀ᶠ n in atTop, 0 < f n)

theorem localTransfer : localClaim := ArrowGrid.local_limit

namespace Sampling
open EastPins ArrowGrid RankPin

def second (s : ℕ) (u : ℕ → ℝ) := smooth (fun i => u i ^ 2) s 0

def hasRule {J : ℕ} (w h : ℕ) (k : Fin J → ℕ) (weights : Fin J → ℝ) : Prop :=
  let m := volume w h
  let evalAt := fun r i : ℕ => if i = r then
    1 / smooth (fun l => if l = r then 1 else 0) m 0 else (0:ℝ)
  let err := fun i : ℕ => (2 * (i:ℝ) - m) -
    ∑ j, weights j * (evalAt (k j) i - evalAt (m-k j) i)
  (∀ j, k j ≤ m) ∧ (∀ j, 0 ≤ weights j) ∧
  ∃ (s l : ℕ) (F E : ℕ → ℝ), 0 < s ∧ l ≤ s ∧ s ≤ m ∧
    (∀ v : ℕ → ℝ, smooth (fun i => ratio w h i * v i) m 0 =
      smooth (fun i => F i * smooth v (m-s) i) s 0 + smooth (fun i => E i * v i) m 0) ∧
    (∀ j, j < l → smooth err (m+1-l) j = 0) ∧
    4 * second s F * ((s:ℝ) / m)^l * second m err ≤ 1 ∧
    4 * second m E * second m err ≤ 1

def fewClaim : Prop :=
  ∀ {N : ℕ} (star : Fin N) (k : ℕ → ℕ → Fin N → ℕ) (B : ℕ → ℕ → Fin N → ℝ),
    (∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      hasRule w n (k w n) (B w n)) →
    (∀ a : ℝ, 1 ≤ a → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n:ℝ)⌋₊
      ∀ j, j ≠ star →
        -C ≤ B w n j * (ratio w n (k w n j) - ratio w n (volume w n - k w n j))) →
    (∀ a : ℝ, 1 ≤ a → Tendsto (fun n : ℕ =>
      let w := ⌊a * (n:ℝ)⌋₊
      B w n star * (ratio w n (k w n star) - ratio w n (volume w n - k w n star))) atTop atTop) →
    ∀ a : ℝ, 1 ≤ a →
      let f := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto f atTop atTop ∧ (∀ᶠ n in atTop, 0 < f n)

theorem one : fewClaim := @RankMix.one_large
end Sampling

namespace Direction

theorem planar (w k : ℕ) (hk : 0 < k) (E V : ℕ → ℕ → Prop) :
    (∃ j, ArrowDual.Reached ⟨E,V⟩ w k w j) ↔
      ¬∃ i, ArrowDual.Reached ⟨fun j i => ¬ E i j, fun j i => ¬ V i j⟩ k w k i :=
  ArrowDual.crossing_iff _ _ _ hk

abbrev Bits (w k : ℕ) := Finset (Fin w × Fin k)

def boards {w k : ℕ} (a : 0 < w) (b : 0 < k) (r : ℕ) : ℕ :=
  let loc := fun i j => ((⟨i % w,Nat.mod_lt _ a⟩ : Fin w), (⟨j % k,Nat.mod_lt _ b⟩ : Fin k))
  ∑ pair : Bits w k × Bits w k, if pair.1.card = r ∧
    ∃ j, ArrowDual.Reached ⟨fun x y => loc x y ∈ pair.1, fun x y => loc x y ∈ pair.2⟩ w k w j
    then 1 else 0

theorem twoCounts {w k r : ℕ} (a : 0 < w) (b : 0 < k) (hr : r ≤ w*k) :
    boards a b r + boards b a (w*k-r) = (w*k).choose r * 2^(w*k) :=
  ArrowDual.counts a b hr

end Direction

namespace Cancellation

def contribution {w h : ℕ} (ω : Configuration w h) (e : Vertex w h × Vertex w h) : ℝ :=
  let step := fun u v : Vertex w h =>
    if OrientedPivotal ω u v then
      if squaredRadius u < squaredRadius v then (1:ℝ) else -1
    else 0
  (step e.1 e.2 + step e.2 e.1) / 2

def bound : Prop :=
  ∀ (w h : ℕ) (outside : (Vertex w h × Vertex w h) → Configuration w h → ℝ)
    (t radiusCost : ℝ), 0 < t →
    let S := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
    let test := fun x : ℝ => -max (-max (x/t) (-1)) (-1)
    (∀ e, ∀ ω ∈ S, contribution ω e ≠ 0 →
      |(signedCount ω : ℝ) - outside e ω| ≤ radiusCost) →
    ∑ ω ∈ S, |(signedCount ω : ℝ)| ≤ S.card * t +
      (∑ e, |∑ ω ∈ S, contribution ω e * test (outside e ω)|) +
        radiusCost / t * ∑ e, ∑ ω ∈ S, |contribution ω e|

theorem absolute : bound := PivotalRings.absolute_grid

end Cancellation

namespace Fluctuation

theorem uniform (n : ℕ) (hn : 0 < n) (shift : ℝ) :
    1/12 ≤ PivotalSpread.walk n (fun z => if (n:ℝ) ≤ 2*z^2 then 1 else 0) shift :=
  PivotalSpread.spread n hn shift

theorem mixed {α : Type*} (I : Finset α) (p offset : α → ℝ)
    (steps : α → ℕ) {B M : ℝ} (pos : 0 < B) (prob : ∀ i ∈ I, 0 ≤ p i)
    (unit : ∑ i ∈ I, p i = 1) (mean : B ≤ ∑ i ∈ I, p i * steps i)
    (second : ∑ i ∈ I, p i * (steps i : ℝ)^2 ≤ M) :
    B^2 ≤ 48*M * ∑ i ∈ I, p i * PivotalSpread.walk (steps i)
      (fun z => if (steps i : ℝ) ≤ 2*z^2 ∧ B ≤ 2*steps i then 1 else 0) (offset i) :=
  PivotalSpread.mixture I p offset steps pos prob unit mean second

end Fluctuation

namespace StripBias

theorem uniform {α : Type*} [Fintype α] (x : α)
    (P : ℕ → α → α → ℝ) (f a b : ℕ → α → ℝ) (z : ℕ → ℝ)
    {r e B D : ℝ} (r1 : r ≤ 1) (pe : 0 ≤ e)
    (pd : 0 ≤ D) (budget : e*B ≤ r*D)
    (unit : ∀ t i, ∑ k, P t i k = 1) (nn : ∀ t i k, 0 ≤ P t i k)
    (minor : ∀ t i, r ≤ P t i x)
    (next : ∀ t i, f (t+1) i = ∑ k, P t i k * f t k)
    (range0 : ∀ i j, f 0 i - f 0 j ≤ B)
    (ma : ∀ t, ∑ k, a t k = 1) (mb : ∀ t, ∑ k, b t k = 1)
    (na : ∀ t k, 0 ≤ a t k) (density : ∀ t k, (1-e)*a t k ≤ b t k)
    (left : ∀ t, z t = ∑ k, a t k * f t k)
    (right : ∀ t, z (t+1) = ∑ k, b t k * f t k) (n : ℕ) :
    |z n - z 0| ≤ D :=
  CutBias.tail x P f a b z r e B D r1 pe pd budget unit nn minor next range0
    ma mb na density left right n

theorem order {a b c d A B C D m t : ℝ} (m0 : 0 ≤ m) (t0 : 0 ≤ t)
    (pd : |d| ≤ 1) (pb : |b| ≤ 1) (pa : |A| ≤ m) (pc : |C| ≤ m)
    (ea : |a-A| ≤ m*t) (ec : |c-C| ≤ m*t)
    (eb : |b-B| ≤ t) (ed : |d-D| ≤ t)
    (gap : 4*m*t < a*d-c*b) : C*B < A*D :=
  CutBias.determinant m0 t0 pd pb pa pc ea ec eb ed gap

theorem second (t d : ℕ) :
    ((t:ℤ)+d) * (2^t - 1) + d * (2^t - 1) ≤ t * ((2:ℤ)^(t+d) - 1) ∧
    3 * ((d:ℤ) * (2^t - 1)) ≤ t * ((2:ℤ)^(t+d) - 1) :=
  CutBias.boundary t d

end StripBias

namespace Gaps

open PercolationGrid

theorem pair {w h : ℕ} (a : Configuration w h) (u p q v : Vertex w h)
    (hu : u ≠ p) (hv : q ≠ v) (distinct : s(u,p) ≠ s(q,v))
    (h1 : s(u,p) ∉ a) (h2 : s(q,v) ∉ a) (path : (openGraph a).Reachable p q) :
    (¬ Crosses a ∧ PivotalGaps.Left a u ∧ PivotalGaps.Right a v ∧
      ¬ PivotalGaps.Left a p ∧ ¬ PivotalGaps.Right a q) ↔
      OrientedPivotal (insert s(u,p) (insert s(q,v) a)) u p ∧
      OrientedPivotal (insert s(u,p) (insert s(q,v) a)) q v :=
  PivotalGaps.fill a u p q v hu hv distinct h1 h2 path

theorem half (t : List (ℕ × ℤ)) (r : ℕ) (size : PivotalGaps.lengthSum t ≤ 2*r+1)
    (bits : ∀ b ∈ t, b.2 = 0 ∨ b.2 = 1) (terminal : PivotalGaps.last 1 t = 0) :
    0 ≤ PivotalGaps.row 1 t r := by
  have b := PivotalGaps.half t 1 r size (Or.inr rfl) bits
  rw [terminal] at b
  omega

theorem bound (D : ℕ → ℝ) (N : ℕ) (c B : ℝ)
    (surplus : ∀ j < N, 2 * (2:ℝ)^j * c ≤ 2 * D (2^j) - D (2^(j+1)))
    (endpoint : -(2:ℝ)^N * B ≤ D (2^N)) : N*c - B ≤ D 1 :=
  PivotalGaps.lower D N c B surplus endpoint

end Gaps

end
end Percolation

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``triangleFree, ``hurwitz, ``closedGap, ``puncturedGap,
      ``Percolation.cutBound,
      ``CutFlow.two_units,
      ``Percolation.pairIdentity,
      ``Percolation.derivative,
      ``Percolation.sparse,
      ``Percolation.rankTransfer,
      ``Percolation.localTransfer,
      ``Percolation.Sampling.one,
      ``Percolation.Direction.planar,
      ``Percolation.Direction.twoCounts,
      ``ArrowDual.half,
      ``ArrowDual.moment_duality,
      ``Percolation.Cancellation.absolute,
      ``PivotalRings.signed_orders,
      ``PivotalRings.clip_bound,
      ``PivotalRings.exterior,
      ``Percolation.Fluctuation.uniform,
      ``Percolation.Fluctuation.mixed,
      ``PivotalSpread.second,
      ``PivotalSpread.fourth,
      ``Percolation.StripBias.uniform,
      ``Percolation.StripBias.order,
      ``Percolation.Gaps.pair,
      ``Percolation.Gaps.half,
      ``Percolation.Gaps.bound,
      ``PivotalGaps.neutral,
      ``PivotalGaps.choices,
      ``PivotalGaps.telescope,
      ``PivotalGaps.scale,
      ``CutBias.compare,
      ``Percolation.StripBias.second,
      ``RankMix.poincare,
      ``RankMix.thin,
      ``RankMix.error_bound,
      ``RankMix.paired_bound,
      ``RankMix.within_one,
      ``RankMix.finite_test,
      ``ArrowGrid.score_eq,
      ``ArrowGrid.localization,
      ``ArrowGrid.cutoff_size,
      ``ArrowGrid.central_iff,
      ``ArrowGrid.band_estimate,
      ``ArrowGrid.switching,
      ``ArrowGrid.transform,
      ``ArrowGrid.support,
      ``ArrowGrid.monotone_of_shape,
      ``ArrowGrid.submulti,
      ``ArrowGrid.rank_bound,
      ``ArrowGrid.rank_to_sparse,
      ``RankPin.rank_criterion,
      ``EastPins.single_pin,
      ``EastPins.finite_bound,
      ``SignedContacts.weighted,
      ``DirectedResponse.mix_slope,
      ``ZerolessDensity.legal_iff,
      ``ZerolessDensity.transition,
      ``ZerolessDensity.count_bound,
      ``ZerolessDensity.geometric_margin,
      ``ZerolessDensity.literal_count,
      ``ZerolessDensity.nonzero_words_divisible_by_two_pow,
      ``ZerolessDensity.five_block_margin,
      ``ZerolessDensity.mask_budget_10000,
      ``ZerolessDensity.mask_budget_2000,
      ``Zeroless40.leading_iff_endpoints,
      ``Zeroless40.leading_of_witness,
      ``Zeroless40.even_power_reflect,
      ``Zeroless40.full_sieve_survivors,
      ``Zeroless40.arbitrary_suffix_survivors,
      ``Zeroless40.suffix_progression,
      ``Zeroless40.prefix_suffix_survivors,
      ``ZerolessSparse.extra_digit,
      ``ZerolessSparse.suffix_zero,
      ``ZerolessSparse.prefix_zero,
      ``ZerolessSparse.long_gap,
      ``GolayCode.covered,
      ``GolayCode.checkC,
      ``GolayCode.checkD,
      ``GolayCode.distanceC,
      ``GolayCode.distanceD,
      ``GolayCode.dualRows,
      ``GolayCode.shortening,
      ``GolayBound.incoming,
      ``GolayBound.outgoing,
      ``GolayBound.fee_eq,
      ``GolayBound.cubic_bound,
      ``GolayBound.with_ancillas,
      ``GolayBound.network_size,
      ``GolayBound.cut_to_path,
      ``GolayBound.parallel_return,
      ``GolayBound.gate_bound,
      ``QuquartAudit.rigid72,
      ``QuquartAudit.rigid359] do
    let used ← Lean.collectAxioms decl
    let unexpected := used.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms: {unexpected}"
    Lean.logInfo m!"{decl}: {used}"

end Audit
