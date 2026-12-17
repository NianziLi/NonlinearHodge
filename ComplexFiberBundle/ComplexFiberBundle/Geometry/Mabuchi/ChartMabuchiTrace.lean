import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
import ComplexFiberBundle.Analysis.HarmonicMaps.DonaldsonCorlette
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace MeasureTheory
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace V Q]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The ambient Mabuchi equation in an arbitrary real chart. The velocity
and acceleration are measured in normalized potential units, and the
inverse metric contracts the polarized covariant Hessian. -/
def MabuchiAt (g : U → U → U → ℝ) (F : U → Forms n Y) (b : U) : Prop :=
  (∀ c z, z ∈ (c : Patch n Y).dom → ∀ a d,
    ContDiffAt ℝ ∞ (fun s => F s c z a d) b) ∧
  ∃ (k : ℕ) (e : Module.Basis (Fin k) ℝ U) (a : Fin k → Fin k → ℝ) (Γ : U → U → U),
    (∀ i j : Fin k, (∑ l : Fin k, a i l * g b (e l) (e j)) =
      if i = j then (1 : ℝ) else 0) ∧
    koszulAt g b Γ ∧
    ∃ D A : U → Y → ℝ,
      (∀ v, AmbientSpeed (fun t : ℝ => F (b + t • v)) (D v)) ∧
      (∀ v, AmbientAcceleration (fun t : ℝ => F (b + t • v)) (A v)) ∧
      ∑ i, ∑ j, a i j • ((2:ℝ)⁻¹ • (A (e i + e j) - A (e i) - A (e j)) -
        D (Γ (e i) (e j))) = 0

/-- The equation on the covering space, in the preferred charts
of the base and local inverse sheets of the projection. -/
def MabuchiInSheets (S : ComplexManifold.{0}) {D : Type} [TopologicalSpace D]
    (π : D → S.carrier) (ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (F : D → Forms n Y) : Prop :=
  ∀ d : D,
    let x := π d
    let χ := chartAt S.model x
    let b := χ x
    let g : S.carrier → S.model → S.model → ℝ :=
      fun s u v => ωS s u (Complex.I • v)
    ∃ σ : S.model → D, σ b = d ∧
      (∀ᶠ z in 𝓝 b, ContinuousAt σ z ∧ π (σ z) = χ.symm z) ∧
      MabuchiAt (chartPairing g x) (F ∘ σ) b

/-- Second jet in a fixed quotient chart. -/
def ChartJet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Q]
    (q : Q) (p : ℝ → Q) (v w : V) : Prop :=
  p 0 = q ∧ ContinuousAt p 0 ∧ Jet (chartAt V q ∘ p) ∧
    deriv (chartAt V q ∘ p) 0 = v ∧ deriv (deriv (chartAt V q ∘ p)) 0 = w

abbrev connection [IsManifold 𝓘(ℝ,V) ∞ Q] (m : Q → V →L[ℝ] V →L[ℝ] ℝ) (q : Q) :=
  metricChristoffel (metricInChart m q) (chartAt V q q)

open private koszul_of_metric from ComplexFiberBundle.Analysis.HarmonicMaps.HeatTensionInSheets

variable [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ Q]
  {m : Q → V →L[ℝ] V →L[ℝ] ℝ}

theorem koszul_unique (hm : IsSmoothRiemannianMetric V m) (q : Q)
    {Γ : V → V → V}
    (hΓ : koszulAt (chartPairing (fun p u v => m p u v) q) (chartAt V q q) Γ) :
    Γ = fun u v => connection m q u v := by
  have h := mem_chart_source V q
  have k := koszul_of_metric ((metricInChart_smooth hm q q h).differentiableAt (by decide))
    (metricInChart_isInvertible m hm.2.1 h)
    (q := chartPairing (fun p u v => m p u v) q)
    (Filter.Eventually.mono ((chartAt V q).open_target.mem_nhds ((chartAt V q).map_source h))
      fun _ hz => chartPairing_eq_metricInChart m q hz)
  funext u v
  apply metricInChart_injective m hm.2.1 h
  apply ContinuousLinearMap.ext
  intro w
  rw [← chartPairing_eq_metricInChart m q ((chartAt V q).map_source h),
      ← chartPairing_eq_metricInChart m q ((chartAt V q).map_source h)]
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((hΓ u v w).trans (k u v w).symm)

theorem connection_symm (hm : IsSmoothRiemannianMetric V m) (q : Q) (u v : V) :
    connection m q u v = connection m q v u := by
  have h := mem_chart_source V q
  have k := koszul_of_metric ((metricInChart_smooth hm q q h).differentiableAt (by decide))
    (metricInChart_isInvertible m hm.2.1 h)
    (q := chartPairing (fun p u v => m p u v) q)
    (Filter.Eventually.mono ((chartAt V q).open_target.mem_nhds ((chartAt V q).map_source h))
      fun _ hz => chartPairing_eq_metricInChart m q hz)
  have he : (fun z => chartPairing (fun p a b => m p a b) q z u v) =
      fun z => chartPairing (fun p a b => m p a b) q z v u :=
    funext fun _ => hm.1 _ _ _
  apply metricInChart_injective m hm.2.1 h
  apply ContinuousLinearMap.ext
  intro w
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← chartPairing_eq_metricInChart m q ((chartAt V q).map_source h),
      ← chartPairing_eq_metricInChart m q ((chartAt V q).map_source h)]
  unfold connection
  rw [k,k,he,add_comm]

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ Q] in
theorem chartJet_line {b : U} {f : U → Q} (hf : ContinuousAt f b)
    (h : ContDiffAt ℝ ∞ (chartAt V (f b) ∘ f) b) (v : U) :
    let F := chartAt V (f b) ∘ f
    ChartJet V (f b) (fun t : ℝ => f (b + t • v)) (fderiv ℝ F b v)
      (fderiv ℝ (fderiv ℝ F) b v v) := by
  intro F
  let c := fun t : ℝ => b + t • v
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have dc (t : ℝ) : HasDerivAt c v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add b
  have ec : c 0 = b := by simp [c]
  have hc' : ContDiffAt ℝ ∞ F (c 0) := by rw [ec]; exact h
  have ed : deriv c = fun _ => v := funext (fun t => (dc t).deriv)
  refine ⟨congrArg f ec,(hf.comp_of_eq hc.continuous.continuousAt ec),
    smooth_jet (hc'.comp 0 hc.contDiffAt),?_,?_⟩
  · exact ((hc'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).deriv.trans
      (by rw [ec])
  · exact ((smooth_jet hc.contDiffAt).chain hc').deriv.trans (by simp [ed,ec])

/-- Taking a linear pushforward of the coordinate Hessian and tracing it
recovers the velocity and acceleration formulation of the equation. -/
theorem transfer_trace (hm : IsSmoothRiemannianMetric V m)
    (j : Q → Forms n Y) {f : U → Q} {b : U} {g : U → U → U → ℝ}
    (hf : ContinuousAt f b)
    (hj : ∀ c z, z ∈ (c : Patch n Y).dom → ∀ a d,
       ContDiffAt ℝ ∞ (fun s => j (f s) c z a d) b)
    (h : zeroTensionInCharts g (chartPairing (fun p u v => m p u v) (f b))
      (chartAt V (f b) ∘ f) b)
    (L : V →ₗ[ℝ] (Y → ℝ))
    (hL : ∀ (p : ℝ → Q) v w, ChartJet V (f b) p v w →
      AmbientSpeed (j ∘ p) (L v) ∧
      AmbientAcceleration (j ∘ p) (L (w + connection m (f b) v v))) :
    MabuchiAt g (j ∘ f) b := by
  let F := chartAt V (f b) ∘ f
  let A := fderiv ℝ F b
  let H := fderiv ℝ (fderiv ℝ F) b
  let C := connection m (f b)
  let B := fun x y => H x y + C (A x) (A y)
  obtain ⟨hs,k,e,a,Γ,Γ',ha,hΓ,hΓ',ht⟩ := h
  have eq : Γ' = fun x y => C x y := koszul_unique hm (f b) hΓ'
  rw [eq] at ht
  have hd (v : U) := hL _ _ _ (chartJet_line hf hs v)
  refine ⟨hj,k,e,a,Γ,ha,hΓ,fun v => L (A v), fun v => L (B v v),
    fun v => (hd v).1,fun v => (hd v).2,?_⟩
  have sym (u v : U) : H u v = H v u := hs.isSymmSndFDerivAt (by simp) u v
  have sc (u v : V) : C u v = C v u := connection_symm hm _ u v
  have hp (u v : U) : (2:ℝ)⁻¹ • (B (u + v) (u + v) - B u u - B v v) = B u v := by
    have hb : B (u + v) (u + v) - B u u - B v v = (2:ℝ) • B u v := by
      simp only [B,map_add,add_apply,sym v u,sc (A v) (A u),two_smul]
      abel
    rw [hb,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have e₀ : L (HarmonicReduction.tension (fun i => e i) a Γ (fun x y => C x y) F b) = 0 :=
    (congrArg L ht).trans (map_zero L)
  refine Eq.trans ?_ e₀
  unfold HarmonicReduction.tension
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub,← map_sub,← map_smul,hp,← map_sub,map_smul]
  rfl

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
