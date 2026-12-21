import NonlinearBKNMorphism.Geometry.Linearization.FlatDerivativeLaws

/-!
# Global Chern and associated covariant derivatives

Read a connection in the unitary frames of a linear harmonic bundle.
The derivative with positive Higgs sign is dual to the flat pullback.
The Chern derivative is their midpoint.
-/

noncomputable section
open Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology InnerProduct

namespace NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas

variable {S ι B E : Type*} [TopologicalSpace S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : AdaptedAtlas S ι B E)

set_option maxHeartbeats 1400000

local notation "IB" => 𝓘(ℝ,B)
local notation "F" => A.verticalBundle.Fiber

/-- Covariant derivative of a section, given the matrices in the unitary atlas. -/
def derivative (D : ι → EndForm B E) (σ : ∀ x, F x) (s : S) (v : B) : F s :=
  let i := A.indexAt s
  let t := A.baseChart i s
  let b := A.velocity i s v
  (show E from A.covariant σ s v) + (D i b t - A.flatMatrix i b t) (σ s)

def IsConnection (D : ι → EndForm B E) : Prop :=
  (∀ (σ : ∀ x, F x) s, IsLinearMap ℝ (A.derivative D σ s)) ∧
  (∀ (σ τ : ∀ x, F x) s, A.SectionDiffAt σ s → A.SectionDiffAt τ s → ∀ v,
    A.derivative D (σ + τ) s v = A.derivative D σ s v + A.derivative D τ s v) ∧
  (∀ (σ : ∀ x, F x) s (f : S → ℂ), A.SectionDiffAt σ s → MDifferentiableAt IB 𝓘(ℝ,ℂ) f s →
    ∀ v, A.derivative D (fun x => f x • σ x) s v = f s • A.derivative D σ s v +
      (show ℂ from mfderiv IB 𝓘(ℝ,ℂ) f s v) • σ s) ∧
  ∀ (σ : ∀ x, F x) i s, s ∈ (A.baseChart i).source → A.SectionDiffAt σ s → ∀ v,
    (A.verticalBundle.localTriv i ⟨s,A.derivative D σ s v⟩).2 =
      fderiv ℝ (A.coefficients σ i) (A.baseChart i s) (A.velocity i s v) +
        D i (A.velocity i s v) (A.baseChart i s) (A.coefficients σ i (A.baseChart i s))

private theorem derivative_at (D : ι → EndForm B E) (σ : ∀ x, F x) (s : S) (v : B) :
    let i := A.indexAt s
    let t := A.baseChart i s
    let b := A.velocity i s v
    A.derivative D σ s v =
      fderiv ℝ (A.coefficients σ i) t b + D i b t (A.coefficients σ i t) := by
  let i := A.indexAt s
  have hs : A.coefficients σ i (A.baseChart i s) = σ s :=
    (A.coefficients_at σ (A.covers s)).trans
      (A.verticalBundle.coordChange_self i s (A.covers s) (σ s))
  simp only [derivative,covariant,frameCovariant]
  rw [hs]
  have h (x a : E) (G L : E →L[ℂ] E) :
      x + G a + (L - G) a = x + L a := by
    rw [sub_apply]
    abel
  exact h _ _ _ _

theorem connection_of_matrices (hA : A.Smooth) (hl : A.CovariantLaws)
    (D : ι → EndForm B E)
    (hD : ∀ i s, s ∈ (A.baseChart i).source →
      IsLinearMap ℝ (fun v => D i v (A.baseChart i s)))
    (hc : ∀ i j s, s ∈ (A.baseChart i).source → s ∈ (A.baseChart j).source → ∀ v a,
      derivEnd (jet (A.change i j)) v (A.baseChart i s) a +
        D j (fderiv ℂ (A.transition i j) (A.baseChart i s) v) (A.baseChart j s)
          (A.verticalBundle.coordChange i j s a) =
        A.verticalBundle.coordChange i j s (D i v (A.baseChart i s) a)) :
    A.IsConnection D := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ s
    obtain ⟨da,ds⟩ := hD _ _ (A.covers s)
    constructor
    · intro v w
      rw [A.derivative_at,A.derivative_at,A.derivative_at]
      rw [map_add,map_add,da,add_apply]
      abel
    · intro c v
      rw [A.derivative_at,A.derivative_at]
      erw [map_smul,map_smul,ds,smul_apply,smul_add]
      rfl
  · intro σ τ s hσ hτ v
    simp only [derivative]
    erw [hl.2.1 σ τ s hσ hτ, Pi.add_apply,map_add]
    abel
  · intro σ s f hσ hf v
    simp only [derivative]
    rw [hl.2.2.1 σ s f hσ hf]
    have aux (x y z : E) (T : E →L[ℂ] E) :
        f s • x + y + T (f s • z) = f s • (x + T z) + y := by
      rw [map_smul,smul_add]
      abel
    exact aux _ _ _ _
  · intro σ i s hi hσ v
    let j := A.indexAt s
    have hj : s ∈ (A.baseChart j).source := A.covers s
    change A.verticalBundle.coordChange j i s (A.derivative D σ s v) = _
    rw [A.derivative_at]
    rw [A.velocity_change hA hj hi,A.frame_derivative σ hA hj hi hσ,
      A.coefficients_change σ hj hi, add_assoc,hc j i s hj hi,map_add]

def chernDerivative := A.derivative (fun i => (A.data i).chern)
def associatedDerivative := A.derivative (fun i => (A.data i).associated)

theorem chern_laws (hA : A.Smooth) (h : A.LinearHarmonic) (hl : A.CovariantLaws) :
    A.IsConnection (fun i => (A.data i).chern) :=
  A.connection_of_matrices hA hl _ (fun i _ hi =>
    (h.localEquations i _ ((A.baseChart i).map_source hi)).connectionLinear) h.chern

theorem associated_laws (hA : A.Smooth) (h : A.LinearHarmonic) (hl : A.CovariantLaws) :
    A.IsConnection (fun i => (A.data i).associated) := by
  apply A.connection_of_matrices hA hl _ _ h.flat
  intro i s hi
  let t := A.baseChart i s
  have ht := h.localEquations i t ((A.baseChart i).map_source hi)
  obtain ⟨da,ds⟩ := ht.connectionLinear
  obtain ⟨ta,ts⟩ := ht.type10
  constructor
  · intro v w
    unfold Chart.associated
    rw [da v w,ta v w,map_add]
    abel
  · intro a v
    have hm : (A.data i).higgs (a • v) t = a • (A.data i).higgs v t := by
      simpa only [Complex.coe_smul] using ts (a : ℂ) v
    unfold Chart.associated
    have ha : ContinuousLinearMap.adjoint (a • (A.data i).higgs v t) =
        a • ContinuousLinearMap.adjoint ((A.data i).higgs v t) := by
      rw [← Complex.coe_smul, map_smulₛₗ]
      simp
    rw [ds a v,hm,ha,smul_add,smul_add]

theorem chern_midpoint (σ : ∀ x, F x) (s : S) (v : B) :
    A.associatedDerivative σ s v + A.covariant σ s v =
      A.chernDerivative σ s v + A.chernDerivative σ s v := by
  unfold associatedDerivative chernDerivative
  rw [A.derivative_at,A.derivative_at]
  simp only [covariant,frameCovariant,flatMatrix, Chart.associated,add_apply,sub_apply]
  abel

/-- In a unitary frame the two derivatives with opposite signs are
metric duals. This applies to arbitrary differentiable section germs. -/
theorem derivative_pairing (h : A.LinearHarmonic) (σ τ : ∀ x, F x)
    (s : S) (hs : A.SectionDiffAt σ s) (ht : A.SectionDiffAt τ s) (v : B) :
    let i := A.indexAt s
    let t := A.baseChart i s
    fderiv ℝ (fun r => inner ℂ (A.coefficients σ i r) (A.coefficients τ i r)) t
      (A.velocity i s v) =
      inner ℂ (show E from A.associatedDerivative σ s v) (show E from τ s) +
        inner ℂ (show E from σ s) (show E from A.covariant τ s v) := by
  let i := A.indexAt s
  let t := A.baseChart i s
  have e (u : ∀ x, F x) : A.coefficients u i t = u s :=
    (A.coefficients_at u (A.covers s)).trans
      (A.verticalBundle.coordChange_self i s (A.covers s) (u s))
  have hi : (A.data i).associated (A.velocity i s v) t = -(A.flatMatrix i (A.velocity i s v) t)† := by
    unfold Chart.associated flatMatrix
    rw [map_sub,map_sub,(h.localEquations i t ((A.baseChart i).map_source (A.covers s))).metric,
      adjoint_adjoint]
    abel
  dsimp only
  rw [associatedDerivative,A.derivative_at]
  unfold covariant frameCovariant
  rw [fderiv_inner_apply ℂ (hs i (A.covers s)) (ht i (A.covers s)),hi]
  have aux (u w a b : E) (D : E →L[ℂ] E) :
      inner ℂ a w + inner ℂ u b =
        inner ℂ (a + (-D†) u) w + inner ℂ u (b + D w) := by
    rw [inner_add_left,inner_add_right,neg_apply,inner_neg_left,adjoint_inner_left]
    abel
  rw [e σ,e τ]
  exact (add_comm _ _).trans (aux _ _ _ _ _)

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
