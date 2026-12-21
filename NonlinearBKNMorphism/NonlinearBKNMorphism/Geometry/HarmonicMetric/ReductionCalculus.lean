import NonlinearBKNMorphism.Geometry.Correspondence.ChernGerm
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedConnection

/-!
# The curvature calculation for principal frame coordinates

The Jacobian term is pluriharmonic. Its removal recovers the model
vertical curvature and makes the mixed components of the Chern form
vanish along the complex tangent of the reduction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Coupling.Global Filter Subfibrations
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 750000

section Germ
variable {B V M : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [TopologicalSpace M] [ChartedSpace B M]
    [IsManifold 𝓘(ℂ,B) 1 M] (L : Bochner.Line.Atlas B M)

theorem pull_germ {φ : V → M} {x : V}
    (hφ : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,B) ∞ φ x) :
    ContDiffAt ℝ ∞ (L.logWeight (φ x) ∘ φ) x ∧
    ∀ v w, -(4 * Real.pi)⁻¹ * levi (L.logWeight (φ x) ∘ φ) x ![v,w] =
      val L.c₁ (φ x) ![D V B φ x v,D V B φ x w] := by
  let _ := complexAtlasSmooth B M
  let _ := realAtlasOfComplex B M
  let c := chartAt B (φ x)
  have hc : φ x ∈ c.source := mem_chart_source _ _
  have he : L.logWeight (φ x) ∘ φ =ᶠ[𝓝 x] L.weightChart (φ x) (φ x) ∘ (c ∘ φ) := by
    filter_upwards [hφ.continuousAt.eventually (c.open_source.eventually_mem hc)]
      with y hy
    change L.logWeight (φ x) (φ y) = L.logWeight (φ x) (c.symm (c (φ y)))
    rw [c.left_inv hy]
  have hd := smoothAt_of_complex hφ
  have ht : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ c (φ x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hr := smoothAt_of_complex ht
  have hu : c.symm (c (φ x)) ∈ L.U (φ x) := by rw [c.left_inv hc]; exact L.center _
  have hk := L.chart_log (φ x) (c.map_source hc) hu
  have dg : ContDiffAt ℂ ∞ (c ∘ φ) x := contMDiffAt_iff_contDiffAt.mp (ht.comp x hφ)
  have de (v : V) : fderiv ℝ (c ∘ φ) x v = D V B φ x v := by
    have e := mfderiv_comp x (hr.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact (DFunLike.congr_fun e v).trans (Bochner.Line.Atlas.chart_center (B := B) (φ x) (D V B φ x v))
  refine ⟨(hk.comp x (dg.restrict_scalars ℝ)).congr_of_eventuallyEq he,?_⟩
  intro v w
  rw [levi_congr he,levi_pull (g := c ∘ φ) hk dg,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : fderiv ℝ (c ∘ φ) x ∘ ![v,w] = ![D V B φ x v,D V B φ x w] := by
    funext i
    fin_cases i
    · exact de v
    · exact de w
  rw [h]
  rfl

end Germ

section Curvature
variable {T E : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {p v : T} {z : E} {U : Set T}
    {k : T × E → ℝ} {d : T × E → ℂ} {m : E → ℝ}
    (hk : ContDiffAt ℝ ∞ k (p,z)) (hd : ContDiffAt ℂ ∞ d (p,z)) (hn : d (p,z) ≠ 0)
    (he : ∀ᶠ u in 𝓝 (p,z), u.1 ∈ U → k u = m u.2 - Real.log (‖d u‖ ^ 2))

include hk hd hn he

theorem mixed_zero (hv : Through U p v) (hi : Through U p (Complex.I • v)) (w : E) :
    levi k (p,z) ![(v,0),(0,w)] = 0 := by
  apply mixed_of_reduction hk (hd.inv hn) (inv_ne_zero hn) hv hi _ w
  have hp : p ∈ U := by
    obtain ⟨c,ht,_,hu⟩ := hv
    exact ht ▸ hu.self_of_nhds
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp he
  have e (t : T) (b : E) (ht : t ∈ V) (hb : b ∈ W) (hu : t ∈ U) :
      k (t,b) - Real.log (‖(d (t,b))⁻¹‖ ^ 2) = m b := by
    have h' : k (t,b) = m b - Real.log (‖d (t,b)‖ ^ 2) := h (a := (t,b)) ⟨ht,hb⟩ hu
    rw [h',norm_inv,inv_pow,Real.log_inv]
    ring
  filter_upwards [hW] with b hb
  filter_upwards [hV] with t ht hu
  change k (t,b) - Real.log (‖(d (t,b))⁻¹‖ ^ 2) -
    (k (t,z) - Real.log (‖(d (t,z))⁻¹‖ ^ 2)) =
    k (p,b) - Real.log (‖(d (p,b))⁻¹‖ ^ 2) -
    (k (p,z) - Real.log (‖(d (p,z))⁻¹‖ ^ 2))
  rw [e t b ht hb hu,e t z ht (mem_of_mem_nhds hW) hu,
    e p b (mem_of_mem_nhds hV) hb hp,e p z (mem_of_mem_nhds hV) (mem_of_mem_nhds hW) hp]

theorem vertical_eq (hp : p ∈ U) (a b : E) :
    levi k (p,z) ![(0,a),(0,b)] = levi m z ![a,b] := by
  let t := fun v : E => (p,v)
  have ht : ContDiffAt ℂ ∞ t z := contDiffAt_const.prodMk contDiffAt_id
  have hq : ContDiffAt ℂ ∞ (d ∘ t) z := hd.comp z ht
  have ht' : d (t z) ≠ 0 := hn
  have hx : ∀ᶠ v in 𝓝 z, (k ∘ t) v = m v - Real.log (‖(d ∘ t) v‖ ^ 2) :=
    (ht.continuousAt.eventually he).mono (fun _ h => h hp)
  have hm : ContDiffAt ℝ ∞ m z := by
    refine ((hk.comp z (ht.restrict_scalars ℝ)).add (((hq.restrict_scalars ℝ).norm_sq ℂ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr ht')))).congr_of_eventuallyEq ?_
    filter_upwards [hx] with v hv
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) hv.symm)
  have hd' (v : E) : fderiv ℝ t z v = (0,v) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (x := z) p).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) z)
    exact DFunLike.congr_fun h.fderiv v
  have e := Bochner.Line.Atlas.levi_root (f := k ∘ t) hq ht' hm 1
    (hx.mono fun _ h => by rwa [one_mul])
  rw [one_smul,levi_pull (g := t) hk ht] at e
  rw [← e,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  fin_cases r
  · exact (hd' a).symm
  · exact (hd' b).symm

end Curvature

section Uniqueness
open Graphs.Hamiltonian

variable {A B E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

theorem orthogonal_unique (F : A →L[ℝ] B) (J : E →L[ℝ] A)
    (Ω : Coupling.TwoForm A) (b : B)
    (hd : Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ (E))
    (hs : Function.Surjective F) (hv : ∀ v, F (J v) = 0)
    (hp : ∀ v, v ≠ 0 → 0 < Ω ![J v,J (Complex.I • v)])
    (u : A) (hu : F u = b) (ho : ∀ v, Ω ![u,J v] = 0) (w : A) :
    w = u ↔ F w = b ∧ ∀ a, F a = 0 → Ω ![w,a] = 0 := by
  have hi : Function.Injective J := by
    intro v t he
    apply sub_eq_zero.mp
    by_contra h
    have hh := hp (v-t) h
    rw [map_sub,he,sub_self] at hh
    rw [ContinuousAlternatingMap.map_coord_zero _ 0] at hh
    · exact (lt_irrefl _ hh)
    · rfl
  have hv' : LinearMap.range J.toLinearMap ≤ LinearMap.ker F.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    exact hv v
  have he : LinearMap.range J.toLinearMap = LinearMap.ker F.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le hv'
    have ht := LinearMap.finrank_range_add_finrank_ker F.toLinearMap
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at ht
    rw [LinearMap.finrank_range_of_inj (f := J.toLinearMap) hi]
    omega
  constructor
  · rintro rfl
    refine ⟨hu,fun a ha => ?_⟩
    obtain ⟨v,rfl⟩ := (show a ∈ LinearMap.range J.toLinearMap from he.symm ▸
      (show a ∈ LinearMap.ker F.toLinearMap from ha))
    exact ho v
  · rintro ⟨hw,hw'⟩
    have hm : w - u ∈ LinearMap.ker F.toLinearMap := by
      change F (w-u) = 0
      rw [map_sub,hw,hu,sub_self]
    rw [← he] at hm
    obtain ⟨v,hv'⟩ := hm
    change J v = w - u at hv'
    by_contra h
    have hne : v ≠ 0 := fun hz => h (sub_eq_zero.mp (hv'.symm.trans (by rw [hz,map_zero])))
    have hpos := hp v hne
    let a := J (Complex.I • v)
    change 0 < bilinear Ω (J v) a at hpos
    have h₁ : bilinear Ω w a = 0 := hw' a (hv _)
    have h₂ : bilinear Ω u a = 0 := ho _
    rw [hv',map_sub,LinearMap.sub_apply,h₁,h₂,sub_self] at hpos
    exact lt_irrefl _ hpos

end Uniqueness
end NonlinearBKNMorphism.Polarized.Principal
