import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic

namespace QuquartAudit

-- Rows of the blue matrix after normalizing the first row and column:
-- (1,1,1,1), (1,A,1,c), (1,1,C,c), (1,z,z,y).
theorem rigid72 (A C c z y : ℂ) (ha : A ≠ 1) (hz : z ≠ 1) (hy : y ≠ 1)
    (h163 : y = c*z) (h113 : A*C-A*z-C*z+2*z-1 = 0)
    (h210 : -C*y+C+c*z-c-z+y = 0) (h180 : A*y-A-c*z+c+z-y = 0)
    (h232 : -A*C+A*c+1-2*c+c*C = 0) :
    A = -2 ∧ C = -2 ∧ c = -1/2 ∧ z = -1/2 ∧ y = 1/4 := by
  have eq : (A-C)*(y-1) = 0 := by linear_combination h210 + h180
  have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hy))
  subst C
  have p : (A-1)*(A+1-2*z) = 0 := by linear_combination h113
  have q : (A-1)*(A+1-2*c) = 0 := by linear_combination -h232
  have u := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr ha)
  have v := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr ha)
  have cz : c = z := by linear_combination (u-v)/2
  subst c
  subst y
  have r : (z-1)^2*(2*z+1) = 0 := by linear_combination h180 - (z^2-1)*u
  have t := (mul_eq_zero.mp r).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hz))
  have Z : z = -1/2 := by linear_combination t/2
  have B : A = -2 := by linear_combination u + t
  exact ⟨B, B, Z, Z, by rw [Z]; ring⟩

-- Rows (0,1,1,1), (1,0,1,a), (1,b,0,c), (1,d,e,f).
theorem rigid359 (a b c d e f : ℂ)
    (h51 : -b+d = 0) (h147 : -c+f = 0) (h85 : 1-e = 0)
    (h149 : a-f = 0) (h102 : -d+e = 0) (h204 : a-1 = 0) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h204
  · linear_combination -h51 - h102 - h85
  · linear_combination h204 - h149 - h147
  · linear_combination -h102 - h85
  · linear_combination -h85
  · linear_combination h204 - h149

end QuquartAudit
