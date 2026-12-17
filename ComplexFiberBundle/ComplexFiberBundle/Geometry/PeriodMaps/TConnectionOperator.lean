import ComplexFiberBundle.Geometry.PeriodMaps.RelativeTConnection

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

/-- In a line frame the t-connection acts on a holomorphic scalar
section. The factor τ=2πi matches the chosen exponential sequence. -/
def op (t : S → ℂ) (a : Logarithms hf V) (α : LocalForms hf a)
    (i : a.I) {x : X} (d : Projection D E f x) (g : X → ℂ) (z : X) : ℂ :=
  t (f z) * d.deriv g z + tau * (α i).coeff x d z * g z

theorem leibniz (t : S → ℂ) (i : a.I) {x z : X} (d : Projection D E f x)
    (hd : z ∈ d.c.source) {u v : X → ℂ} (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    op hf t a α i d (u * v) z = u z * op hf t a α i d v z + t (f z) * d.deriv u z * v z := by
  simp only [op,deriv_mul d hd hu hv,Pi.mul_apply]
  ring

theorem op_add (t : S → ℂ) (i : a.I) {x z : X} (d : Projection D E f x)
    (hd : z ∈ d.c.source) {u v : X → ℂ} (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    op hf t a α i d (u + v) z = op hf t a α i d u z + op hf t a α i d v z := by
  simp only [op,deriv_add d hd hu hv,Pi.add_apply]
  ring

theorem op_coordinate (t : S → ℂ) (i : a.I) {x y z : X} (d : Projection D E f x)
    (d' : Projection D E f y) (hz : z ∈ preOpen hf.continuous V) (hi : z ∈ a.patch i)
    (hd : z ∈ d.c.source) (hd' : z ∈ d'.c.source) {g : X → ℂ} (hg : g ∈ oxCoeff D X z) :
    op hf t a α i d g z = d.deriv (fun t => (d'.c t).2) z * op hf t a α i d' g z := by
  have h := ((analyticGerms_iff D z g).mp ((oxCoeff_iff D z g).mp hg)).self_of_nhds
  unfold op
  rw [d.deriv_change_at d' hd hd' (h.mdifferentiableAt (by simp)),
    (α i).change x d y d' z ⟨hz,hi⟩ hd hd']
  ring

theorem deriv_expUnit {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    {u : X → ℂ} (hu : u ∈ oxCoeff D X z) :
    d.deriv (uval ∘ expUnit ∘ u) z = uval (expUnit (u z)) * (d.deriv u z * tau) := by
  have h := ((analyticGerms_iff D z u).mp ((oxCoeff_iff D z u).mp hu)).self_of_nhds
  have he := hasDz (d.coord_diff hd ((expUnit_contMDiff D h).mdifferentiableAt (by simp)))
  have h' := ((hasDz (d.coord_diff hd (h.mdifferentiableAt (by simp)))).mul_const tau).cexp
  have e := he.unique h'
  simp only [Function.comp_apply,Prod.mk.eta,d.c.left_inv hd] at e
  exact e

theorem op_frame_iff {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    {u : X → ℂ} (hu : u ∈ oxCoeff D X z) (i : a.I) (j : a'.I) :
    (∀ v, v ∈ oxCoeff D X z →
      op hf t a α i d ((uval ∘ expUnit ∘ u) * v) z =
        uval (expUnit (u z)) * op hf t a' α' j d v z) ↔
    (α' j).coeff x d z - (α i).coeff x d z = t (f z) * d.deriv u z := by
  have he : uval ∘ expUnit ∘ u ∈ oxCoeff D X z := (unitCoeff_iff D z _).mp (expCoeff D X z u hu)
  constructor
  · intro h
    have h₁ : (1 : X → ℂ) ∈ oxCoeff D X z :=
      Eventually.of_forall fun _ => contMDiffAt_const
    have k := h 1 h₁
    rw [leibniz hf t i d hd he h₁,deriv_expUnit d hd hu] at k
    simp only [op,Function.comp_apply,Pi.one_apply] at k
    apply mul_left_cancel₀ (mul_ne_zero (uval_ne (expUnit (u z))) tau_ne)
    linear_combination -k
  · intro h v hv
    rw [leibniz hf t i d hd he hv,deriv_expUnit d hd hu]
    simp only [op,Function.comp_apply]
    linear_combination -(uval (expUnit (u z)) * tau * v z) * h

/-- The differential identity is equivalent to intertwining the
operators by the line transitions, for every local scalar section. -/
theorem operator_iff :
    Compatible hf t a α ↔ ∀ i j x (d : Projection D E f x) z,
      z ∈ preOpen hf.continuous V → z ∈ a.patch i → z ∈ a.patch j → z ∈ d.c.source →
      ∀ v, v ∈ oxCoeff D X z →
        op hf t a α i d ((uval ∘ (expTransitions D a).val i j) * v) z =
        uval ((expTransitions D a).val i j z) * op hf t a α j d v z := by
  constructor
  · intro h i j x d z hz hi hj hd
    exact (op_frame_iff hf (t := t) (α := α) (α' := α) d hd (a.reg i j z hz hi hj) i j).mpr
      (h i j x d z hz hi hj hd)
  · intro h i j x d z hz hi hj hd
    exact (op_frame_iff hf (t := t) (α := α) (α' := α) d hd (a.reg i j z hz hi hj) i j).mp (h i j x d z hz hi hj hd)

theorem gauge_operator (G : Gauge hf t a α a' α') (i : a'.I) {x z : X}
    (d : Projection D E f x) (hz : z ∈ preOpen hf.continuous V) (hi : z ∈ a'.patch i)
    (hd : z ∈ d.c.source) {v : X → ℂ} (hv : v ∈ oxCoeff D X z) :
    op hf t a α (G.r i) d ((uval ∘ expUnit ∘ G.b i) * v) z =
      uval (expUnit (G.b i z)) * op hf t a' α' i d v z := by
  refine (op_frame_iff hf (t := t) (α := α) (α' := α') d hd (G.hol i z hz hi) (G.r i) i).mpr ?_ v hv
  rw [G.form i x d z hz hi hd,add_sub_cancel_left]

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

omit [IsManifold 𝓘(ℂ,E) 1 S] in
theorem op_holomorphic (ht : Parameter E V t) (i : a.I) {x z : X} (d : Projection D E f x)
    (hz : z ∈ preOpen hf.continuous V) (hi : z ∈ a.patch i)
    (hd : z ∈ d.c.source) {g : X → ℂ} (hg : g ∈ oxCoeff D X z) :
    op hf t a α i d g ∈ oxCoeff D X z := by
  have hτ : (fun _ : X => tau) ∈ oxCoeff D X z :=
    Eventually.of_forall fun _ => contMDiffAt_const
  have hdg := (oxCoeff_iff D z _).mpr (d.deriv_analytic_of_mem hd ((oxCoeff_iff D z _).mp hg))
  have hα := (oxCoeff_iff D z _).mpr ((α i).hol x d z ⟨hz,hi⟩ hd)
  exact (oxCoeff D X z).add_mem (mul_mem (param_mem hf ht hz) hdg)
    (mul_mem (mul_mem hτ hα) hg)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
