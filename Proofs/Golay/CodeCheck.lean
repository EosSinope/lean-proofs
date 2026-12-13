import Std

/- Binary words use bit i for the coefficient of X^i.
   The kernel reduces the word enumeration directly. -/
namespace GolayCode

def g : Nat := 1 + 2^2 + 2^4 + 2^5 + 2^6 + 2^10 + 2^11
def h : Nat := g ^^^ (g <<< 1)

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | len+1, word => word % 2 + weight len (word / 2)

/-- Branch on whether the next shifted generator row occurs in the XOR. -/
def checkWords (test : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, x => test x
  | k+1, row, x =>
    checkWords test k (2*row) x && checkWords test k (2*row) (x ^^^ row)

/-- Sum of the selected rows, least significant coefficient first. -/
def encode : Nat → Nat → Nat → Nat → Nat
  | 0, _, x, _ => x
  | k+1, row, x, mask =>
    encode k (2*row) (if mask % 2 = 0 then x else x ^^^ row) (mask / 2)

theorem covered (test : Nat → Bool) (k row x mask : Nat)
    (ok : checkWords test k row x = true) : test (encode k row x mask) = true := by
  induction k generalizing row x mask with
  | zero => exact ok
  | succ k ih =>
    rw [checkWords, Bool.and_eq_true] at ok
    rw [encode]
    split
    · exact ih _ _ _ ok.1
    · exact ih _ _ _ ok.2

def enough (d w : Nat) : Bool := w == 0 || decide (d ≤ weight 23 w)

set_option maxHeartbeats 8000000 in
theorem checkC : checkWords (enough 7) 12 g 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem checkD : checkWords (enough 8) 11 h 0 = true := by decide +kernel

theorem distanceC (mask : Nat) (nz : encode 12 g 0 mask ≠ 0) :
    7 ≤ weight 23 (encode 12 g 0 mask) := by
  simpa [enough, nz] using covered (enough 7) 12 g 0 mask checkC

theorem distanceD (mask : Nat) (nz : encode 11 h 0 mask ≠ 0) :
    8 ≤ weight 23 (encode 11 h 0 mask) := by
  simpa [enough, nz] using covered (enough 8) 11 h 0 mask checkD

def orthogonal : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, row, word =>
    (weight 23 (word &&& row) % 2 == 0) && orthogonal k (2*row) word

def checkRows : Nat → Nat → Bool
  | 0, _ => true
  | k+1, row => orthogonal 12 g row && checkRows k (2*row)

theorem dualRows : checkRows 11 h = true := by decide +kernel

/-- A d-dimensional binary space on k sites with minimum distance delta
    satisfies this inequality by summing weights of all its words. -/
def fits (k d delta : Nat) : Bool :=
  d == 0 || decide ((2^d - 1) * delta ≤ k * 2^(d-1))

set_option maxHeartbeats 4000000 in
theorem shortening :
    ∀ k c d : Fin 12,
      fits k.val c.val 7 = true → fits k.val d.val 8 = true →
      min 6 k.val + c.val + d.val ≤ k.val := by
  decide +kernel

end GolayCode
