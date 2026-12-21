import NonlinearBKNMorphism.Cohomology.Sections.ChernChart

/-!
# Exterior differentiation of a one-form in centered coordinates

A single test at the center of each preferred chart gives the identity
on all Euclidean plots by naturality of exterior differentiation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Topology Coupling Coupling.Global
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exterior differential computed at the center of the preferred chart. -/
def derivativeOne (η : M → E →L[ℝ] ℝ) : Subfibrations.TwoForm E M :=
  fun s => show Coupling.TwoForm E from extDeriv (asOne ∘ plotOne η (chartAt E s).symm) (chartAt E s s)

variable (η : M → E →L[ℝ] ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem derivativeOne_apply (s : M)
    (hd : DifferentiableAt ℝ (plotOne η (chartAt E s).symm) (chartAt E s s)) (v w : E) :
    val (derivativeOne η) s ![v,w] =
      fderiv ℝ (plotOne η (chartAt E s).symm) (chartAt E s s) v w -
      fderiv ℝ (plotOne η (chartAt E s).symm) (chartAt E s s) w v :=
  extDeriv_asOne hd v w

theorem center_chart_derivative (p : M) (v : E) : D E E (chartAt E p) p v = v := by
  let c := chartAt E p
  have h : p ∈ c.source := mem_chart_source _ _
  have he : c ∘ c.symm =ᶠ[𝓝 (c p)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source h)] with y hy using c.right_inv hy
  have hc := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := p)).contMDiffAt
    (c.open_source.mem_nhds h)
  have hh := Subfibrations.deriv_inChart (hc.mdifferentiableAt (by simp))
  rw [he.fderiv_eq,fderiv_id] at hh
  exact DFunLike.congr_fun hh.symm v

/-- A chart test for the existence of a smooth global primitive. -/
theorem primitiveOf_center
    (hs : ∀ s : M, ContDiffAt ℝ ∞ (plotOne η (chartAt E s).symm) (chartAt E s s)) :
    PrimitiveOf η (derivativeOne η) := by
  intro n p U ho hp
  have main (x : Fin n → ℝ) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (plotOne η p) x ∧
      extDeriv (asOne ∘ plotOne η p) x = plot (derivativeOne η) p x := by
    let s := p x
    let c := chartAt E s
    let g := c ∘ p
    have h : p x ∈ c.source := mem_chart_source _ _
    have hg : ContDiffAt ℝ ∞ g x :=
      (((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := s)).contMDiffAt
        (c.open_source.mem_nhds h)).comp x (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
    have he : plotOne η p =ᶠ[𝓝 x] fun y =>
        (plotOne η c.symm (g y)).comp (fderiv ℝ g y) := by
      have hi : c.symm ∘ g =ᶠ[𝓝 x] p := by
        filter_upwards [(hp.continuousOn.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds
          (c.open_source.mem_nhds h)] with y hy using c.left_inv hy
      filter_upwards [hi.eventuallyEq_nhds, (hg.of_le (m := 1) (by simp)).eventually (by simp),
        hg.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source h))]
        with y hy hdy hyc
      have hcc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := s)).contMDiffAt
        (c.open_target.mem_nhds hyc)
      have k := plotOne_comp η (p := c.symm) (g := g)
        (hcc.mdifferentiableAt (by simp)) (hdy.differentiableAt (by simp))
      unfold plotOne D at k ⊢
      rwa [hy.self_of_nhds,hy.mfderiv_eq] at k
    have h₀ : ContDiffAt ℝ ∞ (plotOne η c.symm) (g x) := hs s
    constructor
    · exact ((h₀.comp x hg).clm_comp (hg.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq he
    have hk : asOne ∘ plotOne η p =ᶠ[𝓝 x] fun z =>
        ((asOne ∘ plotOne η c.symm) (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
      filter_upwards [he] with z hz
      simp only [Function.comp_apply,hz]
      rfl
    have h₁ : ContDiffAt ℝ ∞ (asOne ∘ plotOne η c.symm) (g x) :=
      asOne.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
      (g x) h₀
    have hd : fderiv ℝ g x = D (Fin n → ℝ) E p x := by
      have hh := mfderiv_comp x
        (((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := s)).contMDiffAt
          (c.open_source.mem_nhds h)).mdifferentiableAt (by simp))
        ((hp.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hh
      apply ContinuousLinearMap.ext
      intro v
      rw [show fderiv ℝ g x = _ from hh]
      exact center_chart_derivative (p x) (D (Fin n → ℝ) E p x v)
    rw [hk.extDeriv_eq,extDeriv_pullback (h₁.differentiableAt (by simp)) hg (by simp),hd]
    rfl
  exact ⟨fun x hx => (main x hx).1.contDiffWithinAt, fun x hx => (main x hx).2⟩

end NonlinearBKNMorphism.Bochner
