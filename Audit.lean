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

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``triangleFree, ``hurwitz, ``closedGap, ``puncturedGap,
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
