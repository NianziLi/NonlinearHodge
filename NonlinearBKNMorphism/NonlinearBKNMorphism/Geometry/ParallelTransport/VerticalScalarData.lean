import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalTameStep
noncomputable section
open Filter
namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

def radius (i : ℕ) : ℝ := 1/2 + (1/2)^(i+1)
def innerRadius (i : ℕ) : ℝ := radius (i+1) + (radius i - radius (i+1))/3
def outerRadius (i : ℕ) : ℝ := radius (i+1) + 2*(radius i - radius (i+1))/3
def stepD (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (i : ℕ) (h a : ℝ) :=
  rate C (innerRadius i) (outerRadius i) m 2 * (smoothingCost h D 16 * a)
def stepP (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (i : ℕ) (h a H : ℝ) :=
  firstCost C m 16 (innerRadius i) (outerRadius i) h D a H

structure ScalarSchedule (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (P h a H : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < h i
  small : ∀ i, h i ≤ 1
  sum : Summable h
  low : ∀ i, a i = h i ^ 6
  high : ∀ i, H i = 1 / h i ^ 4
  ratio : ∀ i, h (i+1) = h i * Real.sqrt (h i)
  space : ∀ i, outerRadius i + (16:ℕ) * h i < radius i
  move : ∀ i, stepD C m D i (h i) (a i) ≤ h i ^ 4
  quarter : ∀ i, stepD C m D i (h i) (a i) ≤ 1/4
  margin : ∀ i, radius (i+1) + stepD C m D i (h i) (a i) < innerRadius i
  lowStep : ∀ i, 48 * (stepP C m D i (h i) (a i) (H i) +
    4 * stepD C m D i (h i) (a i) * a i) ≤ a (i+1)
  highStep : ∀ i, P 16 * highCost C m 16 16 (radius (i+1)) (innerRadius i) (outerRadius i)
    (h i) D (stepD C m D i (h i) (a i)) (H i) ≤ H (i+1)

theorem radius_bounds (i : ℕ) :
    1/2 < radius (i+1) ∧ radius (i+1) < innerRadius i ∧
    innerRadius i < outerRadius i ∧ outerRadius i < radius i ∧ radius i ≤ 1 := by
  have h : 0 < (1/2:ℝ)^(i+1) := by positivity
  have h' : (1/2:ℝ)^(i+1) ≤ 1/2 := by
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  simp only [innerRadius, outerRadius, radius, pow_succ _ (i+1)]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
