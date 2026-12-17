import ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameSpeed
import ComplexFiberBundle.Geometry.HodgeVariation.ChernCompactSpeeds
import ComplexFiberBundle.Geometry.HodgeVariation.ChernRightVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)
variable {Q E S ι κ α F : Type*}
    [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {A : Atlas Q E S G ι} {D : Charts S (Fin 2 → ℝ) α}
    {j : CurveAtlas S κ} {u : FixedTensor ι E (Coord d)} {R : Set Q}
    {i : κ} {z : ℂ}

omit [ConnectedSpace G] [T2Space G] in
theorem frame_centered_speed (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (hu : fixedPair A H₀ 1 F u)
    (hj : CurveCompatible j D) (hz : z ∈ (j.e i).target)
    {g : G} {l : ι} (hl : A.R g (U.σ i z) ∈ (A.c l).source) :
    let p := A.R g (U.σ i z)
    ∃ T : E →L[ℝ] ℂ × Coord d,
      (∀ γ : ℝ → Q, ∀ w : E, Velocity A l p γ w →
        HasDerivAt (fun t => j.e i (A.π (γ t))) (T w).1 0 ∧
        HasDerivAt (fun t => (H₀).c 1 (U.ratio pr i (γ t) * g⁻¹)) (T w).2 0) ∧
      ∀ w : E, T (u.J l (A.c l p) w) = Complex.I • (T w) ∧
        u.Φ l (A.c l p) w = (T w).1 • adjointAt H₀ 1 g⁻¹ (U.φ i z) := by
  obtain ⟨T,hT,hf⟩ := frame_speed U pr hg hu hj hz (k := g) ((Λ).mem g) hl
  refine ⟨T,?_,hf⟩
  intro γ w hw
  refine ⟨(hT γ w hw).1,?_⟩
  change HasDerivAt (fun t => e ((U.ratio pr i (γ t) * g⁻¹) * (1:G)⁻¹)) _ _
  simp only [inv_one,mul_one]
  exact (hT γ w hw).2

omit [ConnectedSpace G] [T2Space G] in
theorem reduction_relative (hR : Reduction A K R) (pr : Principal A D H₀)
    {p q : Q} (hp : p ∈ R) (hq : q ∈ R) {a b : G} {v : Q}
    (ha : p = A.R a v) (hb : q = A.R b v) : a⁻¹ * b ∈ K := by
  have hπ : A.π p = A.π q :=
    ((A.fibers v p).mpr ⟨a,ha.symm⟩).symm.trans ((A.fibers v q).mpr ⟨b,hb.symm⟩)
  obtain ⟨s,hs⟩ := hR (A.π q)
  have h := hs.self_of_nhds.2.2
  obtain ⟨x,hx,h₁⟩ := (h _ hπ).mp hp
  obtain ⟨y,hy,h₂⟩ := (h q rfl).mp hq
  have e₁ : A.R (a⁻¹ * b) p = q := by rw [ha,pr.act,mul_inv_cancel_left,hb]
  have e₂ : A.R (x⁻¹ * y) p = q := by rw [← h₁,pr.act,mul_inv_cancel_left,h₂]
  have e₃ : A.R ((a⁻¹ * b)*(x⁻¹ * y)⁻¹) p = p := by
    rw [← pr.act,e₁,← e₂,pr.act,mul_inv_cancel,pr.unit]
  rw [mul_inv_eq_one.mp (pr.free _ _ e₃)]
  exact K.mul_mem (K.inv_mem hx) hy

theorem compact_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (σ : Cartan L K) (hR : Reduction A K R)
    {c : ℂ → G} (hc : ∀ y ∈ (j.e i).target, A.R (c y) (U.σ i y) ∈ R)
    (hcd : ProductChart.Into H₀ c z) (hz : z ∈ (j.e i).target)
    (dag : Coord (Λ).dim ≃ₛₗ[starRingEnd ℂ] Coord (Λ).dim)
    (hdag : ∀ v, dag v = adjointAt H₀ 1 (c z) (σ.adjoint (adjointAt H₀ 1 (c z)⁻¹ v)))
    (γ : ℝ → Q) (h₀ : γ 0 = A.R (c z) (U.σ i z)) (hγ : ContinuousAt γ 0)
    (hr : ∀ᶠ t in 𝓝 0, γ t ∈ R) {a : ℂ} {w : Coord (Λ).dim}
    (hb : HasDerivAt (fun t => j.e i (A.π (γ t))) a 0)
    (hf : HasDerivAt (fun t => (H₀).c 1 (U.ratio pr i (γ t) * (c z)⁻¹)) w 0) :
    dag (w-rightVelocity H₀ 1 c z a) = -(w-rightVelocity H₀ 1 c z a) := by
  let ψ := fun t => j.e i (A.π (γ t))
  let f := U.ratio pr i ∘ γ
  let g := c ∘ ψ
  have hx : A.π (γ 0) = (j.e i).symm z :=
    ((A.fibers (U.σ i z) (γ 0)).mpr ⟨c z,h₀.symm⟩).symm.trans (U.frame i _ hz).1.2.1
  have hy : A.π (γ 0) ∈ (j.e i).source := hx.symm ▸ (j.e i).map_target hz
  have hψ : ψ 0 = z := by rw [show ψ 0 = j.e i (A.π (γ 0)) from rfl,hx,(j.e i).right_inv hz]
  have hfc : ContinuousAt f 0 := (U.ratio_continuous pr i _ hy).comp hγ
  have hgc : ContinuousAt g 0 := (show ContinuousAt c (ψ 0) by rw [hψ];exact hcd.1).comp hb.continuousAt
  have hf₀ : f 0 = c z := U.ratio_eq pr ((j.e i).map_target hz) (by rw [U.section_value hz];exact h₀)
  have hg₀ : g 0 = c z := congrArg c hψ
  have hgy : HasDerivAt (fun t => (H₀).c 1 (g t * (c z)⁻¹)) (rightVelocity H₀ 1 c z a) 0 := by
    let F := fun y => (H₀).c 1 (c y * (c z)⁻¹)
    have hd : HasFDerivAt F (fderiv ℝ F z) (ψ 0) := by
      rw [hψ]
      exact ((rightChart_smooth hg hcd).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt (0:ℝ) hb
  have hk : ∀ᶠ t in 𝓝 0, (g t)⁻¹ * f t ∈ K := by
    filter_upwards [hr,(A.cπ.continuousAt.comp hγ).eventually
      ((j.e i).open_source.eventually_mem hy)] with t ht ht'
    have ha : A.R (g t) (U.sectionAt i (A.π (γ t))) ∈ R := hc (ψ t) ((j.e i).map_source ht')
    exact reduction_relative hR pr ha ht rfl (U.recover pr i _ ht').symm
  have hd := quotient_speed hg hf₀ hg₀ hfc hgc hf hgy
  have hv := velocity_skew σ (f := fun t => (g t)⁻¹ * f t)
    (by simp [hf₀,hg₀]) (hgc.inv.mul hfc) hk hd
  rw [hdag,hv]
  exact (map_neg (hg.adjointEquiv (c z)) ((hg.adjointEquiv (c z)).symm _)).trans
    (congrArg Neg.neg ((hg.adjointEquiv (c z)).apply_symm_apply _))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
