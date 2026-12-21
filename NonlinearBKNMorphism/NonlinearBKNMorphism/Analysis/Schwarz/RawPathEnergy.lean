import NonlinearBKNMorphism.Analysis.Schwarz.RawParallel
import NonlinearBKNMorphism.Analysis.Schwarz.PathEnergyBound
import NonlinearBKNMorphism.Analysis.Schwarz.MetricHopfRinow

/-!
# Riemannian path energy in unitary holomorphic coordinates

Both metrics use the same real tangent vector, expressed once by
the tangent coordinate change and once by the complex derivative of
the inverse chart. The equality of the pairings transports smoothness
from the matrix of the Hermitian metric and identifies the path energy
that controls the intrinsic distance.
-/

noncomputable section
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete
namespace NonlinearBKNMorphism.Schwarz

open Manifold ChernLu.Normal Complex Filter Set Bochner NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem tangent_change_chart (s : S) {x : B} (hx : x ∈ (chartAt B s).target)
    (v : B) :
    tangentCoordChange 𝓘(ℝ,B) s ((chartAt B s).symm x) ((chartAt B s).symm x) v =
      Coupling.Global.D B B (chartAt B s).symm x v := by
  let e := chartAt B s
  let r := e.symm x
  have hr := e.map_target hx
  have he := (chartChange_hasFDerivAt hr (mem_chart_source B r)).fderiv
  rw [show chartAt B s r = x from e.right_inv hx] at he
  have h : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e.symm x :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  unfold Coupling.Global.D mfderiv
  rw [ite_eq_left h]
  change _ = fderivWithin ℝ (chartAt B r ∘ e.symm) (Set.range (id : B → B)) x v
  rw [Set.range_id, fderivWithin_univ]
  exact (DFunLike.congr_fun he v).symm

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
private theorem realForm_unitary (p : S) (v w : B) :
    (baseComplex B S).realForm Ω p v w =
      (inner ℂ (unitary Ω hΩ p v) (unitary Ω hΩ p w)).re := by
  let g := (baseComplex B S).realForm Ω p
  have hs : g w v = g v w := hΩ.symmetric p w v
  have h (u : B) : ‖unitary Ω hΩ p u‖ ^ 2 = g u u := unitary_norm Ω hΩ p u
  have ha := h (v+w)
  simp only [map_add,add_apply,norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex,hs,h] at ha
  change g v w = _
  linarith only [ha]

theorem metricInChart_raw (s : S) {x : B} (hx : x ∈ (chartAt B s).target) (v w : B) :
    metricInChart ((baseComplex B S).realForm Ω) s x v w =
      (inner ℂ (rawMetric Ω hΩ s (unitary Ω hΩ s x) (unitary Ω hΩ s v))
        (unitary Ω hΩ s w)).re := by
  let e := chartAt B s
  let t := e.symm x
  let U := unitary Ω hΩ s
  let F := rawMap Ω hΩ s (U x)
  have he (v : B) : F (U v) =
      unitary Ω hΩ t (tangentCoordChange 𝓘(ℝ,B) s t t v) := by
    rw [tangent_change_chart s hx, backD_real s x hx]
    simp only [F,U,t,e,rawMap,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  change (baseComplex B S).realForm Ω t (tangentCoordChange 𝓘(ℝ,B) s t t v)
    (tangentCoordChange 𝓘(ℝ,B) s t t w) =
    (inner ℂ (ContinuousLinearMap.adjoint F (F (U v))) (U w)).re
  rw [ContinuousLinearMap.adjoint_inner_left,he,he,realForm_unitary Ω hΩ]

include hΩ in
theorem metricInChart_raw_smooth (s : S) {x : B} (hx : x ∈ (chartAt B s).target) :
    ContDiffAt ℝ ∞ (metricInChart ((baseComplex B S).realForm Ω) s) x := by
  let U := (unitary Ω hΩ s).toContinuousLinearMap.restrictScalars ℝ
  let A := ((ContinuousLinearMap.compL ℝ B (Model B) ℝ).flip U).comp (innerSL ℝ)
  have hx' : (unitary Ω hΩ s).symm (U x) ∈ (chartAt B s).target := by
    change (unitary Ω hΩ s).symm (unitary Ω hΩ s x) ∈ _
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hs := (Schwarz.rawMetric_smooth Ω hΩ s hx').comp x U.contDiff.contDiffAt
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ (Model B) (Model B) ℝ ℝ).contDiff.contDiffAt.comp x hs
  apply ((contDiffAt_const (c := A)).clm_comp
    (hr.clm_comp (contDiffAt_const (c := U)))).congr_of_eventuallyEq
  filter_upwards [(chartAt B s).open_target.mem_nhds hx] with y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change metricInChart ((baseComplex B S).realForm Ω) s y v w =
    inner ℝ (rawMetric Ω hΩ s (U y) (U v)) (U w)
  rw [metricInChart_raw Ω hΩ s hy]
  have h (p q : Model B) : (inner ℂ p q).re = inner ℝ p q := by
    have hr : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + 2 * inner ℝ p q + ‖q‖ ^ 2 :=
      norm_add_sq (𝕜 := ℝ) p q
    have hc : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + 2 * (inner ℂ p q).re + ‖q‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) p q
    linarith only [hr,hc]
  exact h _ _

def density {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : V → V →L[ℂ] V) (c : ℝ → V) (t : ℝ) : ℝ :=
  (inner ℂ (M (c t) (deriv c t)) (deriv c t)).re

variable [IsManifold 𝓘(ℂ,B) ∞ S] [T3Space S] [ConnectedSpace S]

theorem raw_path_energy_bound (s : S) {q r : S} {a b : ℝ} {c : ℝ → Model B}
    (hq : q ∈ (chartAt B s).source) (hr : r ∈ (chartAt B s).source)
    (hab : a < b) (hc0 : c a = position Ω hΩ s q) (hc1 : c b = position Ω hΩ s r)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t ∧
      (unitary Ω hΩ s).symm (c t) ∈ (chartAt B s).target) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    dist q r ^ 2 ≤ (b-a) * ∫ t in a..b, density (rawMetric Ω hΩ s) c t := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  let U := unitary Ω hΩ s
  let L := U.symm.toContinuousLinearMap.restrictScalars ℝ
  let d := L ∘ c
  let g := (baseComplex B S).realForm Ω
  have h0 : d a = chartAt B s q := by
    change U.symm (c a) = _
    rw [hc0]
    exact U.symm_apply_apply _
  have h1 : d b = chartAt B s r := by
    change U.symm (c b) = _
    rw [hc1]
    exact U.symm_apply_apply _
  have he (t) (ht : t ∈ Icc a b) :
      metricInChart g s (d t) (deriv d t) (deriv d t) = density (rawMetric Ω hΩ s) c t := by
    have hd : deriv d t = U.symm (deriv c t) :=
      (L.hasFDerivAt.comp_hasDerivAt t ((hc t ht).1.differentiableAt (by simp)).hasDerivAt).deriv
    have hx : d t ∈ (chartAt B s).target := (hc t ht).2
    rw [hd,metricInChart_raw Ω hΩ s hx]
    change (inner ℂ (rawMetric Ω hΩ s (U (U.symm (c t))) (U (U.symm (deriv c t))))
      (U (U.symm (deriv c t)))).re = _
    rw [U.apply_symm_apply,U.apply_symm_apply]
    rfl
  refine (path_energy_bound g (hermitian_edist hΩ (Subfibrations.continuous_complexJ B S))
    s h0 h1 hq hr hab ?_).trans_eq ?_
  · intro t ht
    have hx : d t ∈ (chartAt B s).target := (hc t ht).2
    refine ⟨L.contDiff.contDiffAt.comp t (hc t ht).1,hx,?_,
      (metricInChart_raw_smooth Ω hΩ s hx).continuousAt⟩
    rw [he t ht]
    let F := rawMap Ω hΩ s (c t)
    change 0 ≤ (inner ℂ (ContinuousLinearMap.adjoint F (F (deriv c t))) (deriv c t)).re
    rw [ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖F (deriv c t)‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg ‖F (deriv c t)‖
  · congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    exact he

end NonlinearBKNMorphism.Schwarz

