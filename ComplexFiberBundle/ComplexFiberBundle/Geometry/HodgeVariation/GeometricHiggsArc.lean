import ComplexFiberBundle.Geometry.HodgeVariation.GeometricQuadraticDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ}

variable {Q : Parameter} {γ : ℂ → Q.Pts} {t : ℂ}

theorem plot_arc_continuous (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    ContinuousAt γ t :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hγ.continuousAt

theorem plot_arc_differentiable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {b : Q.Pts → Y} (hb : ParamAt Q b (γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    DifferentiableAt ℂ (fun s => b (γ s)) t := by
  obtain ⟨g,hg,he⟩ := hb
  have hd : DifferentiableAt ℂ g ((fun s => (γ s).val) t) := hg.self_of_nhds
  apply (hd.comp t hγ).congr_of_eventuallyEq
  filter_upwards [(plot_arc_continuous hγ).eventually he] with s hs
  exact hs.symm

theorem joint_arc_differentiable {b : Loc Q → Z}
    (hb : jointAt (D := Q) b (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    DifferentiableAt ℂ (fun s => b (z,γ s)) t := by
  obtain ⟨g,hg,he⟩ := hb
  have hd : DifferentiableAt ℂ (fun s => (z,(γ s).val)) t :=
    (differentiableAt_const _).prodMk hγ
  have hnear : ContinuousAt (fun s => (z,γ s)) t :=
    continuousAt_const.prodMk (plot_arc_continuous hγ)
  apply (hg.self_of_nhds.comp t hd).congr_of_eventuallyEq
  exact hnear.eventually he

theorem chartKilling_swap (hc : ComplexSemisimple H e) (a b : Z) :
    hc.chartKilling a b = hc.chartKilling b a := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  exact LinearMap.trace_mul_comm (R := ℂ) (LieAlgebra.ad ℂ Z a) (LieAlgebra.ad ℂ Z b)

variable [FiniteDimensional ℂ Z]

theorem chartKilling_deriv (hc : ComplexSemisimple H e)
    {m : ℂ → Z} (hm : DifferentiableAt ℂ m t) :
    deriv (fun s => hc.chartKilling (m s) (m s)) t =
      2 * hc.chartKilling (m t) (deriv m t) := by
  let B : Z →L[ℂ] Z →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp hc.chartKilling).toContinuousLinearMap
  let K := fun s => hc.chartKilling (m s) (m s)
  have hd := B.hasFDerivAt_of_bilinear hm.hasFDerivAt hm.hasFDerivAt
  have h : deriv K t =
      hc.chartKilling (m t) (deriv m t) + hc.chartKilling (deriv m t) (m t) := by
    exact DFunLike.congr_fun hd.fderiv 1
  rw [chartKilling_swap hc (deriv m t) (m t),← two_mul] at h
  exact h

/-- An actual plot needs to meet the selected chart only at the base point.
The coordinate arc is determined there as a germ. -/
theorem plot_chart_arc {M : Type*} {r : Plots M} (hr : ParamStable r)
    {q : Q.Pts → M} (hq : r Q q) (C : GeometricChart r)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (hx : q (γ t) ∈ Set.range C.c) :
    ∃ a : ℂ → C.D.Pts, (∀ᶠ s in 𝓝 t, C.c (a s) = q (γ s)) ∧
      DifferentiableAt ℂ (fun s => (a s).val) t := by
  have hsat := Descent.family_map hr Q q hq
  let W := q ⁻¹' Set.range C.c
  have hW : IsOpen W := saturated_preimage_open C.open_range hsat
  let x : (paramPart Q W hW).Pts := ⟨(γ t).val,γ t,hx,rfl⟩
  let b (s : ℂ) : (paramPart Q W hW).Pts :=
    if h : γ s ∈ W then ⟨(γ s).val,γ s,h,rfl⟩ else x
  have he : ∀ᶠ s in 𝓝 t, pin Q W hW (b s) = γ s := by
    filter_upwards [(plot_arc_continuous hγ).eventually (hW.mem_nhds hx)] with s hs
    apply Subtype.ext
    change (b s).val = (γ s).val
    unfold b
    rw [dite_eq_left (show γ s ∈ W from hs)]
  have hb : DifferentiableAt ℂ (fun s => (b s).val) t := by
    apply hγ.congr_of_eventuallyEq
    filter_upwards [he] with s hs
    exact congrArg Subtype.val hs
  obtain ⟨a,ha,hea⟩ := C.inverse_on_plot hr hsat
  refine ⟨fun s => a (b s),?_,plot_arc_differentiable (γ := b) (b := fun y => (a y).val)
    (ha.2 (b t)) hb⟩
  filter_upwards [he] with s hs
  exact (hea (b s)).trans (congrArg q hs)

theorem plot_coordinate_diff {M : Type*} {r : Plots M} (hr : ParamStable r)
    {q : Q.Pts → M} (hq : r Q q) {C : GeometricChart r}
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    {a : ℂ → C.D.Pts} (ha : ∀ᶠ s in 𝓝 t, C.c (a s) = q (γ s)) :
    DifferentiableAt ℂ (fun s => (a s).val) t := by
  obtain ⟨b,hb,db⟩ := plot_chart_arc hr hq C hγ ⟨_,ha.self_of_nhds⟩
  apply db.congr_of_eventuallyEq
  filter_upwards [ha,hb] with s hs hs'
  exact congrArg Subtype.val (C.inj (hs.trans hs'.symm))

variable [IsTopologicalGroup G] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {C : GeometricChart (fixed F A j.e H e)}

theorem dQuadratic_along_arc (pr : Principal A D H) (hc : ComplexSemisimple H e)
    {q : Q.Pts → Fiber F A j.e H e} (hq : fixed F A j.e H e Q q)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    {a : ℂ → C.D.Pts} (ha : ∀ᶠ s in 𝓝 t, C.c (a s) = q (γ s))
    (L : (quadratic j) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => L (fiberQuadratic (j := j) pr hc (q (γ s))))
      (L (dQuadratic (j := j) pr hc C (a t)
        (deriv (fun s => (a s).val) t))) t := by
  have da := plot_coordinate_diff (fixed_stable F A j.e H e) hq (C := C) hγ ha
  have hd := (dQuadratic_spec (j := j) pr hc C (a t) L).comp t da.hasFDerivAt
  apply hd.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [ha] with s hs
  rw [← hs]
  exact (chartPull_val C (fun w => L (fiberQuadratic (j := j) pr hc w)) (a s)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
