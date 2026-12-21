import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarGauge

/-!
# Adding one direction to a system of Dolbeault equations

After previously solved directions have been made zero, flatness
says that every coefficient is holomorphic in those directions.
The parametric one-variable problem can therefore preserve them.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {A : E → E → Square n} {U : E → Square n}

/-- The parametric one-variable equation with prescribed holomorphic directions.
Only membership in a neighborhood is requested at the center. -/
def OneVariableSolution (E B : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] : Prop :=
  ∀ {x : E} {a : E → B →L[ℂ] B} (v : E) (l : E →L[ℂ] ℂ), l v = 1 →
    ∀ S : Set E, (∀ w ∈ S, l w = 0) →
      (∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ a p) →
      (∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD a p w = 0) →
      ∀ b : B, ∀ {V : Set B}, V ∈ 𝓝 b →
        ∃ u : E → B, u x ∈ V ∧ ∀ᶠ p in 𝓝 x,
          ContDiffAt ℝ ∞ u p ∧ barD u p v = a p (u p) ∧ ∀ w ∈ S, barD u p w = 0

theorem OneVariableSolution.product {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    (solve : OneVariableSolution E B) (M : B →L[ℂ] B →L[ℂ] B)
    {a : E → B} (v : E) (l : E →L[ℂ] ℂ) (hl : l v = 1)
    (S : Set E) (hS : ∀ w ∈ S, l w = 0)
    (hs : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ a p)
    (ha : ∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD a p w = 0)
    (b : B) {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ u : E → B, u x ∈ V ∧ ∀ᶠ p in 𝓝 x,
      ContDiffAt ℝ ∞ u p ∧ barD u p v = M (a p) (u p) ∧ ∀ w ∈ S, barD u p w = 0 := by
  refine solve (a := M ∘ a) v l hl S hS ?_ ?_ b hV
  · filter_upwards [hs] with p hp
    exact (M.contDiff.restrict_scalars ℝ).contDiffAt.comp p hp
  · filter_upwards [hs,ha] with p hp he
    intro w hw
    rw [barD_holomorphic_comp M.differentiableAt (hp.differentiableAt (by simp)),
      he w hw,map_zero]

omit [IsScalarTower ℝ ℂ E] in
theorem FlatAt.barD_zero_of_vanish (h : FlatAt A x) {w : E}
    (hw : ∀ᶠ y in 𝓝 x, A y w = 0) (v : E) :
    barD (fun y => A y v) x w = 0 := by
  have he := h.flat w v
  have hz : (fun y => A y w) =ᶠ[𝓝 x] (fun _ => 0) := hw
  rw [barD_congr hz v,barD_const,hw.self_of_nhds,zero_mul,mul_zero,sub_zero,sub_zero] at he
  exact he

/-- A smooth invertible frame solving the equation in the directions of S. -/
structure SolvesAt (A : E → E → Square n) (U : E → Square n) (S : Set E) (x : E) : Prop where
  smooth : ContDiffAt ℝ ∞ U x
  unit : IsUnit (U x)
  equation : ∀ v ∈ S, barD U x v = A x v * U x

theorem OneVariableSolution.insert_zero (solve : OneVariableSolution E (Square n))
    (h : ∀ᶠ y in 𝓝 x, FlatAt A y)
    (v : E) (l : E →L[ℂ] ℂ) (hl : l v = 1) (S : Set E) (hS : ∀ w ∈ S, l w = 0)
    (hz : ∀ᶠ y in 𝓝 x, ∀ w ∈ S, A y w = 0) :
    ∃ U : E → Square n, ∀ᶠ y in 𝓝 x, SolvesAt A U (insert v S) y := by
  have hs := h.mono fun _ hy => hy.smooth v
  have ha : ∀ᶠ y in 𝓝 x, ∀ w ∈ S, barD (fun z => A z v) y w = 0 := by
    filter_upwards [h,eventually_eventually_nhds.mpr hz] with y hy hy'
    intro w hw
    exact hy.barD_zero_of_vanish (hy'.mono fun _ he => he w hw) v
  obtain ⟨U,hU,hU'⟩ := solve.product matrixProduct v l hl S hS hs ha 1
    (matrix_unit_nhds isUnit_one)
  have hi := matrix_eventually_unit hU'.self_of_nhds.1.continuousAt (show IsUnit (U x) from hU)
  refine ⟨U,?_⟩
  filter_upwards [hU',hi,hz] with y hy hy' hzy
  refine ⟨hy.1,hy',?_⟩
  rintro w (rfl|hw)
  · exact hy.2.1
  · rw [hy.2.2 w hw,hzy w hw,zero_mul]

end NonlinearBKNMorphism.Dolbeault
