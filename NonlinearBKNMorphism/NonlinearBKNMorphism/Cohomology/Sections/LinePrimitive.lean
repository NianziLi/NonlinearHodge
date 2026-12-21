import NonlinearBKNMorphism.Cohomology.Sections.LineAtlas
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# The Chern current and the exact energy form on the base

The normalized real first Chern form is −Im dA/(2π) in a holomorphic
frame. The metric current descends through the scalar cocycle and its
exterior derivative is the energy form minus 2π |u|² c₁.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Set Coupling.Global
open scoped Manifold ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]

local notation "R" => 𝓘(ℝ,B)
local notation "Z" => 𝓘(ℝ,ℂ)

def Atlas.pull (L : Atlas B S) (i : S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → S) (x : E) : E →L[ℝ] ℂ := (L.A i (p x)).comp (D E B p x)

/-- Smooth connection forms and curvature in all smooth parameters.
Only the imaginary part is needed in the normalized Chern form. -/
def ChernForm (L : Atlas B S) (α : Subfibrations.TwoForm B S) : Prop :=
  ∀ {n : ℕ} (p : (Fin n → ℝ) → S) (U : Set (Fin n → ℝ)), IsOpen U →
    ContMDiffOn 𝓘(ℝ,Fin n → ℝ) R ∞ p U → ∀ i x, x ∈ U → p x ∈ L.U i →
      ContDiffAt ℝ ∞ (L.pull i p) x ∧ ∀ v w,
        (fderiv ℝ (L.pull i p) x v w - fderiv ℝ (L.pull i p) x w v).im =
          -(2 * Real.pi) * plot α p x ![v,w]

variable {L : Atlas B S} {α : Subfibrations.TwoForm B S}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem d_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → S} {f : S → F} {x : E}
    (hf : ContMDiffAt R 𝓘(ℝ,F) ∞ f (p x)) (hp : ContMDiffAt 𝓘(ℝ,E) R ∞ p x) (v : E) :
    fderiv ℝ (f ∘ p) x v = D B F f (p x) (D E B p x v) := by
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

namespace Section

variable (u : Section L)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → S} {x : E} {i : S}

theorem du_pull (hi : p x ∈ L.U i) (hp : ContMDiffAt 𝓘(ℝ,E) R ∞ p x) (v : E) :
    covariant (u.f i ∘ p) (L.pull i p) x v = u.du i (p x) (D E B p x v) := by
  change fderiv ℝ (u.f i ∘ p) x v + u.f i (p x) * _ = _
  rw [d_comp (u.reg i _ hi).1 hp]
  rfl

theorem current_local {U : Set E} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,E) R ∞ p U) (hx : x ∈ U) (hi : p x ∈ L.U i) :
    plotOne u.η p =ᶠ[𝓝 x] current (L.h i ∘ p) (u.f i ∘ p) (L.pull i p) := by
  filter_upwards [ho.mem_nhds hx,(hp.continuousOn.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds
    ((L.opened i).mem_nhds hi)] with y hy hy'
  ext v
  change u.η (p y) (D E B p y v) =
    currentAt (L.h i (p y)) (u.f i (p y)) (covariant (u.f i ∘ p) (L.pull i p) y) v
  rw [u.η_eq (i := i) hy',currentAt_apply,currentAt_apply,
    u.du_pull hy' (hp.contMDiffAt (ho.mem_nhds hy))]

theorem exact (hc : ChernForm L α) : ExactTwo (u.β α) := by
  refine ⟨u.η,?_⟩
  intro n p U ho hp
  have h (x : Fin n → ℝ) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (plotOne u.η p) x ∧
      extDeriv (asOne ∘ plotOne u.η p) x = plot (u.β α) p x := by
    let i := p x
    have hi : p x ∈ L.U i := L.center _
    have hpx := hp.contMDiffAt (ho.mem_nhds hx)
    obtain ⟨hA,hcurv⟩ := hc p U ho hp i x hx hi
    have hh := ((L.smooth i (p x) hi).comp x hpx).contDiffAt
    have hf := ((u.reg i (p x) hi).1.comp x hpx).contDiffAt
    have he := u.current_local ho hp hx hi
    have hs := (current_smooth hh hf hA).congr_of_eventuallyEq he
    refine ⟨hs,two_ext ?_⟩
    intro v w
    have hm (z) : fderiv ℝ (L.h i ∘ p) x z = 2 * L.h i (p x) * (L.pull i p x z).re :=
      (d_comp (L.smooth i _ hi) hpx z).trans (L.compatible i _ hi _)
    rw [extDeriv_asOne (hs.differentiableAt (by simp)),he.fderiv_eq,
      current_differential hh hf hA hm,hcurv,u.du_pull hi hpx,u.du_pull hi hpx,
      plot_eval,plot_eval,u.β_eq α hi,u.length_eq hi]
    simp only [Function.comp_apply]
    ring
  exact ⟨fun x hx => (h x hx).1.contDiffWithinAt,fun x hx => (h x hx).2⟩

def Parallel : Prop := ∀ i s, s ∈ L.U i → ∀ v : B, u.du i s v = 0

def Vanishes : Prop := ∀ i s, s ∈ L.U i → u.f i s = 0

def NowhereZero : Prop := ∀ i s, s ∈ L.U i → u.f i s ≠ 0

theorem length_zero {i s : S} (hi : s ∈ L.U i) : u.lengthSq s = 0 ↔ u.f i s = 0 := by
  rw [u.length_eq hi]
  simp [(L.pos i s hi).ne']

theorem length_chart (hu : u.Parallel) (hp : ContMDiffAt 𝓘(ℝ,E) R ∞ p x) :
    DifferentiableAt ℝ (u.lengthSq ∘ p) x ∧ fderiv ℝ (u.lengthSq ∘ p) x = 0 := by
  let i := p x
  have hi : p x ∈ L.U i := L.center _
  have he : (u.lengthSq ∘ p) =ᶠ[𝓝 x] fun y => (L.h i ∘ p) y * ‖(u.f i ∘ p) y‖ ^ 2 :=
    (u.length_local hi).comp_tendsto hp.continuousAt
  have hh := ((L.smooth i (p x) hi).comp x hp).contDiffAt.differentiableAt (by simp)
  have hf := ((u.reg i (p x) hi).1.comp x hp).contDiffAt.differentiableAt (by simp)
  have hm (z) : fderiv ℝ (L.h i ∘ p) x z = 2 * L.h i (p x) * (L.pull i p x z).re :=
    (d_comp (L.smooth i _ hi) hp z).trans (L.compatible i _ hi _)
  rw [he.differentiableAt_iff,he.fderiv_eq]
  constructor
  · have hg := (conjCLE.toContinuousLinearMap.differentiableAt.comp x hf).mul hf
    have h := hh.mul (reCLM.differentiableAt.comp x hg)
    simpa [Function.comp_def,Pi.mul_def,Complex.sq_norm,Complex.normSq_apply] using h
  · ext v
    rw [norm_deriv hh hf hm,u.du_pull hi hp,hu i _ hi]
    simp

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
local instance : IsManifold R ∞ S := Graphs.realBaseSmooth B S

theorem length_locallyConstant (hu : u.Parallel) : IsLocallyConstant u.lengthSq := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro s
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source _ _
  obtain ⟨r,hr,ho⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hs))
  have hd := fun y (hy : y ∈ Metric.ball (c s) r) =>
    u.length_chart hu ((contMDiffOn_chart_symm (I := R) (x := s) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds (ho hy)))
  filter_upwards [c.open_source.mem_nhds hs,(c.continuousAt hs).preimage_mem_nhds
    (Metric.ball_mem_nhds (c s) hr)] with q hq hq'
  have eq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (c s) r).isPreconnected
    (fun y hy => (hd y hy).1.differentiableWithinAt)
    (fun y hy => (hd y hy).2) hq' (Metric.mem_ball_self hr)
  change u.lengthSq (c.symm (c q)) = u.lengthSq (c.symm (c s)) at eq
  rwa [c.left_inv hq,c.left_inv hs] at eq

theorem dichotomy [PreconnectedSpace S] (hu : u.Parallel) :
    u.Vanishes ∨ u.NowhereZero := by
  by_cases h : ∃ s, u.lengthSq s = 0
  · obtain ⟨s,hs⟩ := h
    exact Or.inl fun _ t ht => (u.length_zero ht).mp
      (((u.length_locallyConstant hu).apply_eq_of_preconnectedSpace t s).trans hs)
  · exact Or.inr fun _ s hs hz => h ⟨s,(u.length_zero hs).mpr hz⟩

end Section

end NonlinearBKNMorphism.Bochner.Line
