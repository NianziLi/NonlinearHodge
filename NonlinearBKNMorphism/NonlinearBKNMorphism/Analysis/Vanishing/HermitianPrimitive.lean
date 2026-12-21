import NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree

/-!
# The Lee-form term for an exact two-form

On a compact Hermitian manifold the trace of dη has integral opposite
to the trace of (ΛdΩ) ∧ η. The proof constructs the dual vector field
of the one-form and computes its divergence with the volume of Ω.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle TopologicalSpace Filter MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian ChernLu
open scoped Manifold Topology ContDiff
open private forward back_eq from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance
open private mvfderiv_chart from NonlinearBKNMorphism.Analysis.ChernLu.TensorCurrent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [CompactSpace M] [T2Space M]
    (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    (η : M → E →L[ℝ] ℝ)

local instance hermitianPrimitiveSmooth : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M
local instance hermitianPrimitiveRank : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

local notation "dimC" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ
local notation "g" => baseMetric Ω hΩ
local notation "A" => MetricTensor.atlas (g) (Module.finBasis ℝ E) dimC
local notation "G" => Frame.hermitianVolume Ω hΩ
local notation "J" => Complex.I

/-- The trace of the Lee form wedged with a real one-form. -/
def leePairing (p : M) : ℝ :=
  ∑ i, (Frame.leeForm Ω hΩ p (fr p i) * η p (J • fr p i) -
    Frame.leeForm Ω hΩ p (J • fr p i) * η p (fr p i))

private def flux (p : M) : TangentSpace 𝓘(ℝ,E) p :=
  show E from ∑ j, (η p (J • fr p j) • fr p j - η p (fr p j) • (J • fr p j))

private theorem back (i : Fin (A).count) (p : M) (hp : p ∈ ((A).patch i).chart.source)
    (j : Fin dimC) :
    let c := ((A).patch i).chart
    D E E c.symm (c p) ((G).v i p j) = fr p j ∧
    D E E c.symm (c p) ((G).w i p j) = J • fr p j := by
  let q := ((g).cover (Module.finBasis ℝ E) dimC).index i
  have he (b : E) :
      D E E (chartAt E q).symm (chartAt E q p) (forward (B := E) q p b) = b := by
    change (D E E (chartAt E q).symm (chartAt E q p)).toLinearMap _ = b
    rw [← back_eq q p hp]
    exact (trivializationAt E (TangentSpace 𝓘(ℝ,E)) q).symmL_continuousLinearMapAt
      (R := ℝ) hp b
  exact ⟨he _,he _⟩

private theorem flux_chart (i : Fin (A).count) (p : M) (hp : p ∈ ((A).patch i).chart.source) :
    let c := ((A).patch i).chart
    mvfderiv 𝓘(ℝ,E) c p (flux Ω hΩ η p) =
      ∑ j, (plotOne η c.symm (c p) ((G).w i p j) • (G).v i p j -
        plotOne η c.symm (c p) ((G).v i p j) • (G).w i p j) := by
  dsimp only
  rw [mvfderiv_chart i p hp]
  have ha := Frame.hermitianVolume_adapted Ω hΩ
  unfold flux
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := back Ω hΩ i p hp j
  simp only [map_sub,map_smul,ha.frameX i p hp,ha.frameY i p hp,plotOne,
    ContinuousLinearMap.comp_apply,((A).patch i).chart.left_inv hp,he.1,he.2]

private theorem flux_dual (i : Fin (A).count) (j : Fin (A).dim) (y : E)
    (hy : y ∈ ((A).patch i).chart.target) :
    (A).weighted (flux Ω hΩ η) i j y =
      ∑ l, (G).D i j l y * plotOne η ((A).patch i).chart.symm y ((A).basis l) := by
  let c := ((A).patch i).chart
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  have hv := flux_chart Ω hΩ η i p hp
  have hb := (G).inverse i p hp (((A).basis.coord j).toContinuousLinearMap.smulRight
    (plotOne η c.symm (((A).patch i).chart p)))
  have he : ((A).patch i).chart p = y := c.right_inv hy
  rw [Finset.sum_eq_single j] at hb
  · simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_true, one_mul, he] at hb
    have hd : ((A).patch i).jac p ≠ 0 := (((A).patch i).positive p hp).ne'
    unfold VolumeAtlas.weighted VolumeAtlas.coordVector
    dsimp only
    rw [div_eq_iff hd, mul_comm _ (((A).patch i).jac p), hv]
    rw [← Module.Basis.coord_apply]
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, he]
    rw [hb]
    exact Finset.sum_congr rfl fun m _ => by simp only [Module.Basis.coord_apply]; ring
  · intro r _ hr
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hr]
  · simp

variable {α : Subfibrations.TwoForm E M} (hp : PrimitiveOf η α)

include hp in
private theorem form_regular (i : Fin (A).count) (y : E)
    (hy : y ∈ ((A).patch i).chart.target) :
    ContDiffAt ℝ 1 (plotOne η ((A).patch i).chart.symm) y :=
  (hp.plot ((A).patch i).chart.open_target contMDiffOn_chart_symm y hy).1.of_le (by simp)

private def dualCurrent : HermitianCurrent (G) where
  α i := plotOne η ((A).patch i).chart.symm
  smooth := form_regular Ω hΩ η hp
  vector := flux Ω hΩ η
  dual := flux_dual Ω hΩ η
  regular i j y hy := by
    have he : (A).weighted (flux Ω hΩ η) i j =ᶠ[𝓝 y] fun z =>
        ∑ l, (G).D i j l z * plotOne η ((A).patch i).chart.symm z ((A).basis l) := by
      filter_upwards [((A).patch i).chart.open_target.mem_nhds hy] with z hz
      exact flux_dual Ω hΩ η i j z hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    apply ContDiffAt.sum
    exact fun l _ => (Frame.hermitianVolume_smooth Ω hΩ i j l y hy).mul
      ((form_regular Ω hΩ η hp i y hy).clm_apply contDiffAt_const)

include hp in
private theorem lee_divergence :
    (A).HasDivergence (flux Ω hΩ η) (fun p =>
      contraction (fr p) (fun a b => Global.val α p ![a,b]) + leePairing Ω hΩ η p) := by
  let d := dualCurrent Ω hΩ η hp
  refine ⟨d.regular,?_⟩
  intro i p h
  rw [show flux Ω hΩ η = d.vector from rfl,d.divergence i p h]
  dsimp only
  let c := ((A).patch i).chart
  have hh := (hp.plot (p := c.symm) c.open_target contMDiffOn_chart_symm (c p) (c.map_source h)).2
  symm
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have e := back Ω hΩ i p h j
    have H := hh ((G).v i p j) ((G).w i p j)
    rw [plot_eval, c.left_inv h,e.1,e.2] at H
    exact H
  · apply Finset.sum_congr rfl
    intro j _
    have e := back Ω hΩ i p h j
    change Frame.leeForm Ω hΩ p (fr p j) * η (c.symm (c p)) (D E E c.symm (c p) ((G).w i p j)) -
      Frame.leeForm Ω hΩ p (J • fr p j) * η (c.symm (c p)) (D E E c.symm (c p) ((G).v i p j)) = _
    rw [c.left_inv h,e.1,e.2]

include hp in
/-- The torsion correction for an exact two-form, written as the trace
of the wedge of the Lee form and its primitive. -/
theorem degree_of_primitive (hn : 0 < dimC) :
    (dimC : ℝ) * twoDegree Ω hΩ α =
      -(∫ p, leePairing Ω hΩ η p ∂wedgeVolume Ω hΩ) := by
  obtain ⟨hi,hs⟩ := (lee_divergence Ω hΩ η hp).stokes
  let μ := (g).volume (Module.finBasis ℝ E) dimC
  let _ := (g).locallyFinite (Module.finBasis ℝ E) dimC
  have hc : Subfibrations.SmoothTwo α := ExactTwo.smooth ⟨η,hp⟩
  have ht : Integrable (fun p => contraction (fr p) (fun v w => Global.val α p ![v,w])) μ :=
    (continuous_two_trace Ω hΩ hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (leePairing Ω hΩ η) μ := by
    simpa only [Pi.sub_def,add_sub_cancel_left] using hi.sub ht
  rw [integral_add ht hl] at hs
  rw [twoDegree_eq_integral Ω hΩ hn,integral_div, wedgeVolume_eq_metric hΩ]
  have hne : (dimC : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hne]
  exact eq_neg_of_add_eq_zero_left hs

end NonlinearBKNMorphism.Bochner
