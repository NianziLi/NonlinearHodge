import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicSheetTrace
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantMetricCoordinates
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramDifferential

noncomputable section

open Filter Matrix ChartedSpace IsManifold
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Frobenius
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G : Type*} [Group G] (K : Subgroup G)
    (ρ : G →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))

local instance gfTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance gfModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance gfCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance gfCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

local notation "pK" => (QuotientGroup.mk : G → G ⧸ K)



variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G]
    (hρ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : E →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G) σ)

local notation "u₀" => unitCoord E G

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)]
    (hs : SmoothQuotientSections E K W)

variable (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))

def gramForm (a : G ⧸ K) :=
  reductionForm (gram K ρ ∘ (chartAt W a).symm) (gramInv K ρ ∘ (chartAt W a).symm)

include hρ hu hσ hs hπ in
omit [LieGroup 𝓘(ℝ,X) ∞ K] in
theorem gram_horizontal (a : G ⧸ K) (g : G) (ha : pK g ∈ (chartAt W a).source) (x : X) :
    let T := σ (Complex.I • differential X E K.subtype x)
    gramForm K ρ W a (pos K W a g) (A X E K W a x g) * ρ g = -(ρ g * (Tᴴ + T)) := by
  let c := chartAt W a
  let F := germ E ρ g
  let t := germ E (pos K W a) g
  let H := gram K ρ ∘ c.symm
  let R := gramInv K ρ ∘ c.symm
  let v := Complex.I • differential X E K.subtype x
  have ht : t u₀ = pos K W a g := germ_center E (pos K W a) g
  have hc : c.symm (t u₀) = pK g := by rw [ht]; exact c.left_inv ha
  have hF : F u₀ = ρ g := germ_center E ρ g
  have hsH : H (t u₀) = (ρ g⁻¹)ᴴ * ρ g⁻¹ := by
    rw [show H (t u₀) = gram K ρ (c.symm (t u₀)) from rfl,hc,gram_mk K ρ hu]
  have hsR : R (t u₀) = ρ g * (ρ g)ᴴ := by
    rw [show R (t u₀) = gramInv K ρ (c.symm (t u₀)) from rfl,hc,gramInv_mk K ρ hu]
  have hP : (F u₀)ᴴ * (H ∘ t) u₀ = ρ g⁻¹ := by
    rw [Function.comp_apply,hF,hsH,← mul_assoc,← conjTranspose_mul,← map_mul,
      inv_mul_cancel,map_one,conjTranspose_one,one_mul]
  have hfg := rep_germ ρ E σ hσ g
  have dF : fderiv ℝ F u₀ v = F u₀ * σ v := by rw [hF]; exact hfg.2 v
  have dH : DifferentiableAt ℝ H (t u₀) := by
    rw [ht]
    exact (gramInChart_smooth K ρ hu E hρ W hs a _ (c.map_source ha)).1.differentiableAt (by simp)
  have dt : DifferentiableAt ℝ t u₀ :=
    (pos_smooth E K W hπ a g ha).differentiableAt (by simp)
  have he : ∀ᶠ z in 𝓝 u₀, F z * (F z)ᴴ * (H ∘ t) z = 1 := by
    filter_upwards [eventually_chart E K W hπ a g ha] with z hz
    let b := g * (chartAt E (1 : G)).symm z
    change ρ b * (ρ b)ᴴ * gram K ρ (c.symm (c (pK b))) = 1
    rw [c.left_inv hz,← gramInv_mk K ρ hu,gramInv_mul]
  have hg := gramVariation hfg.1 (dH.comp u₀ dt) he hP dF
  change F u₀ * (F u₀)ᴴ * fderiv ℝ (H ∘ t) u₀ v =
    -(F u₀ * ((σ v)ᴴ + σ v) * ρ g⁻¹) at hg
  rw [fderiv_comp u₀ dH dt,ContinuousLinearMap.comp_apply,hF,← hsR,ht] at hg
  change R (pos K W a g) * fderiv ℝ H (pos K W a g) (fderiv ℝ t u₀ v) * ρ g = _
  rw [hg, neg_mul,mul_assoc _ (ρ _) (ρ _),← map_mul,inv_mul_cancel,map_one,mul_one]

section parallel

private lemma derivative_parallel {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F D : U → HMat n} {b v : U} {T : HMat n}
    (hF : DifferentiableAt ℝ F b) (hD : DifferentiableAt ℝ D b)
    (hunit : IsUnit (F b)) (dF : fderiv ℝ F b v = F b * T)
    (he : ∀ᶠ z in 𝓝 b, D z * F z = -(F z * (T + T))) :
    fderiv ℝ D b v = 0 := by
  have hd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun z => D z * F z) =ᶠ[𝓝 b] fun z => -(F z * (T + T)) from he)
  have h := congrArg (fun f : U →L[ℝ] HMat n => f v) hd
  rw [fdMul hD hF, fderiv_fun_neg, neg_apply,
    fdMul hF (differentiableAt_const _), fderiv_const_apply, zero_apply,
    mul_zero, zero_add, dF, ← mul_assoc, he.self_of_nhds, neg_mul] at h
  have h1 : F b * (T + T) * T = F b * T * (T + T) := by
    simp only [mul_add, add_mul]
  rw [h1, add_eq_left] at h
  exact hunit.mul_right_cancel (h.trans (zero_mul _).symm)

variable [IsTopologicalGroup G] [FiniteDimensional ℂ E] [FiniteDimensional ℝ W]
    (m : (G ⧸ K) → W →L[ℝ] W →L[ℝ] ℝ)
    (hinv : ∀ (b : G) (q : G ⧸ K) (v w : W),
        m (b • q)
          (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
          (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = m q v w)
    (hJ : ∀ g : G, Function.Bijective (translatedFrame X E K W g))
    (hm : IsSmoothRiemannianMetric W m)
    (hsm : ∀ a r : G ⧸ K, r ∈ (chartAt W a).source →
      ContDiffAt ℝ ∞ (metricInChart m a) (chartAt W a r))

include hρ hu hσ hs hπ hi hinv hJ hm hsm in
/-- The logarithmic derivative of the Gram map is parallel along every
geodesic for the given invariant metric. Only left invariance is used. -/
theorem gram_parallel (a : G ⧸ K) (t : W) (ht : t ∈ (chartAt W a).target) (v : W) :
    fderiv ℝ (gramForm K ρ W a) t v v =
      gramForm K ρ W a t (metricChristoffel (metricInChart m a) t v v) := by
  let c := chartAt W a
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (c.symm t)
  have ha : pK g ∈ c.source := hg.symm ▸ c.map_target ht
  have ht' : pos K W a g = t := by
    change c (pK g) = t
    rw [hg, c.right_inv ht]
  obtain ⟨x,rfl⟩ := A_surj X E K W hπ hs hJ a g ha v
  let u := Complex.I • differential X E K.subtype x
  let B := gramForm K ρ W a
  let Q := germ E (pos K W a) g
  let C := germ E (A X E K W a x) g
  let F := germ E ρ g
  let D := fun z => B (Q z) (C z)
  have hQ : Q u₀ = t := (germ_center E (pos K W a) g).trans ht'
  have hC : C u₀ = A X E K W a x g := germ_center E _ _
  have hF : F u₀ = ρ g := germ_center E _ _
  have ds := gramInChart_smooth K ρ hu E hρ W hs a t ht
  have dB : DifferentiableAt ℝ B (Q u₀) := by
    rw [hQ]
    exact reductionForm_differentiableAt ds.1 ds.2
  have dQ : DifferentiableAt ℝ Q u₀ :=
    (pos_smooth E K W hπ a g ha).differentiableAt (by simp)
  have dC : DifferentiableAt ℝ C u₀ :=
    (A_smooth X E K W hπ a x g ha).differentiableAt (by simp)
  have dF := rep_germ ρ E σ hσ g
  have dD := (dB.hasFDerivAt.comp u₀ dQ.hasFDerivAt).clm_apply dC.hasFDerivAt
  have e : ∀ᶠ z in 𝓝 u₀, D z * F z = -(F z * (σ u + σ u)) := by
    filter_upwards [eventually_chart E K W hπ a g ha] with z hz
    have h := gram_horizontal K ρ hu E hρ σ hσ X W hs hπ a _ hz x
    dsimp only at h
    rw [rep_selfAdjoint K ρ hu E σ hσ X hi] at h
    exact h
  have hd : fderiv ℝ D u₀ u = 0 :=
    derivative_parallel dF.1 dD.differentiableAt
      (by rw [show germ E ρ g u₀ = ρ g from hF]; exact (Group.isUnit _).map ρ)
      (show fderiv ℝ F u₀ u = F u₀ * σ u by rw [hF]; exact dF.2 u) e
  have hΓ : fderiv ℝ C u₀ u =
      -metricChristoffel (metricInChart m a) t (A X E K W a x g) (A X E K W a x g) := by
    rw [← ht']
    exact horizontal_A X E K W hπ hs m hinv hi hJ hm hsm a g ha x x
  have he := congrArg (fun f : E →L[ℝ] HMat n => f u) dD.fderiv
  change fderiv ℝ D u₀ u = B (Q u₀) (fderiv ℝ C u₀ u) +
    fderiv ℝ B (Q u₀) (fderiv ℝ Q u₀ u) (C u₀) at he
  rw [hd,hΓ,hQ,hC,map_neg] at he
  exact (neg_add_eq_zero.mp he.symm).symm

end parallel

end ComplexFiberBundle.Geometry.HarmonicMetrics

open Filter Set NonlinearHodge.PaperGeometry ChartedSpace
open scoped Manifold Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension
open CompactRealFormMetricDescent

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance hkTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance hkModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance hkCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance hkCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts
universe u

variable (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    [FiniteDimensional ℝ S.model] [IsManifold 𝓘(ℝ,S.model) ∞ S.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier} (hc : IsCoveringMap π)
    {ωS g : S.carrier → Bil S.model} (hg : IsSmoothRiemannianMetric S.model g)
    (he : ∀ d u v, g d u v = ωS d u (Complex.I • v))
    (K : Subgroup G.carrier) {n : ℕ} (ρ : G.carrier →* HMat n)
    (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [FiniteDimensional ℝ X]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))

include hc hg he hu hρ hσ hi hsplit in
/-- For a harmonic map into a compact-real-form quotient with any of the
allowed invariant metrics, the Hermitian matrix in every flat sheet solves
the logarithmic harmonic metric equation. -/
theorem harmonic_gram {f : D → G.carrier ⧸ K}
    (hf : harmonicOnQuotient S G π ωS K f)
    {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D} (ht : ∀ᶠ z in 𝓝 x, ContinuousAt τ z ∧
      π (τ z) = (chartAt S.model p).symm z) :
    let H := gram K ρ ∘ f ∘ τ
    let R := gramInv K ρ ∘ f ∘ τ
    let B := reductionForm H R
    let Γ := metricChristoffel (metricInChart g p) x
    ContDiffAt ℝ ∞ H x ∧ ContDiffAt ℝ ∞ R x ∧
    (∀ z, (H z).PosDef ∧ H z * R z = 1 ∧ R z * H z = 1) ∧
    ∀ e : Fin (Module.finrank ℝ S.model) → S.model,
      SpatialFrame (metricInChart g p) x e →
      ∑ i, (fderiv ℝ B x (e i) (e i) - B x (Γ (e i) (e i))) = 0 := by
  intro H R B Γ
  obtain ⟨k,cc,m,hm,hv⟩ := hf
  let W := Fin k → ℝ
  let Q := G.carrier ⧸ K
  let _ : ChartedSpace W Q := cc
  obtain ⟨_,_,hmf,hπ,hs,hsym,hpos,hsm,hinv,_⟩ := hm
  let _ : IsManifold 𝓘(ℝ,W) ∞ Q := hmf
  have hr : IsSmoothRiemannianMetric W m := by
    refine ⟨hsym,hpos,?_⟩
    intro q _ v w
    exact hsm q _ ((chartAt W q).map_source (mem_chart_source _ _)) v w
  have ht' := harmonic_sheet_trace S hc hg he hr hv hx ht
  let q := f (τ x)
  let c := chartAt W q
  let u := fun z => c (f (τ z))
  have hu' : ContDiffAt ℝ ∞ u x := ht'.1
  have hq : u x ∈ c.target := c.map_source (mem_chart_source W _)
  have hsec : SmoothQuotientSections G.model K W := by
    intro y
    obtain ⟨s,hs⟩ := hs y
    exact ⟨s,hs.self_of_nhds.2,hs.mono fun _ h => h.1⟩
  have hleft (b : G.carrier) (y : Q) (v w : W) :
      m (b • y)
        (chartDifferential W W (fun p : Q => b • p) y v)
        (chartDifferential W W (fun p : Q => b • p) y w) = m y v w := by
    obtain ⟨L,hL,hiso⟩ := hinv b
    have e : L = fun p : Q => b • p := by
      funext p
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective p
      exact hL a
    rw [e] at hiso
    exact hiso.2.2 y v w
  have hJ (b : G.carrier) : Function.Bijective (translatedFrame X G.model K W b) := by
    rw [← quotientFrame_eq_translatedFrame X G.model K W hπ hsec]
    exact quotientFrame_bijective X G.model K W hi hsplit hπ hsec b
  have hne : ∀ᶠ z in 𝓝 x, c.symm (u z) = f (τ z) := by
    have hcont := (hv.1.continuousAt (x := τ x)).comp ht.self_of_nhds.1
    filter_upwards [hcont (c.open_source.mem_nhds (mem_chart_source W q))] with z hz
    exact c.left_inv hz
  have eH : H =ᶠ[𝓝 x] (gram K ρ ∘ c.symm) ∘ u :=
    hne.mono fun _ h => congrArg (gram K ρ) h.symm
  have eR : R =ᶠ[𝓝 x] (gramInv K ρ ∘ c.symm) ∘ u :=
    hne.mono fun _ h => congrArg (gramInv K ρ) h.symm
  have ds := gramInChart_smooth K ρ hu G.model hρ W hsec q (u x) hq
  refine ⟨(ds.1.comp x hu').congr_of_eventuallyEq eH, (ds.2.comp x hu').congr_of_eventuallyEq eR,
    fun z => ⟨gram_posDef K ρ _,gram_mul_inv K ρ _,gramInv_mul K ρ _⟩,?_⟩
  intro e he'
  let A := gramForm K ρ W q (u x)
  have hzero := congrArg A (ht'.2 e he')
  rw [map_sum,map_zero] at hzero
  refine Eq.trans (Finset.sum_congr rfl ?_) hzero
  intro i _
  exact reductionForm_pull hu' ds.1 ds.2 eH eR (e i) (Γ (e i) (e i)) _
    (gram_parallel K ρ hu G.model hρ σ hσ X hi W hsec hπ m hleft hJ hr
      (metricInChart_smooth hr) q (u x) hq _)

end ComplexFiberBundle.Geometry.HarmonicMetrics
