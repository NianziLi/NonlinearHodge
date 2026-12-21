import NonlinearBKNMorphism.Geometry.Subbundles.ProjectivePlot

/-!
# Tautological connection on real plots

A unitary change of ambient frame leaves the scalar form unchanged.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection

open Subbundles Subbundles.Projective537 Coupling.Global

variable {B E : Type} {S ι Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Atlas B S E ι}
    (L : A.Connection) {i j : ι} {x : Y} {u : Y → S}
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]

set_option maxHeartbeats 500000

open private innerReal from NonlinearBKNMorphism.Examples.Projective537Curvature

variable {r : Y → E}

/-- Tautological scalar connection in a nonvanishing moving frame. -/
def onPlotLine (i : ι) (u : Y → S) (r : Y → E) :=
  projectedConnection (fun z =>
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (L.inPlot i u z)).flip) r

omit [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem onPlotLine_apply (i : ι) (u : Y → S) (r : Y → E) (x : Y) (w : Fin 1 → Y) :
    L.onPlotLine i u r x w = (‖r x‖ ^ 2)⁻¹ •
      ⟪r x, fderiv ℝ r x (w 0) + L.inPlot i u x (w 0) (r x)⟫_ℂ := rfl

theorem onPlotLine_smooth (hi : u x ∈ A.baseSet i)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u y)
    (hr : ContDiffAt ℝ ∞ r x) (hne : r x ≠ 0) :
    ContDiffAt ℝ ∞ (L.onPlotLine i u r) x := by
  let t : (Y →L[ℝ] ℂ) ≃ₗᵢ[ℝ] Y [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  let f : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  have hR := (contDiffAt_const (c := R)).clm_comp (L.inPlot_smooth hi hu)
  have h₁ := (f.contDiff.contDiffAt.comp x hr).clm_comp hR
  have h₂ := (hr.norm_sq ℂ).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  have h₃ := (innerReal.contDiff.contDiffAt.comp x hr).clm_comp
    ((hr.fderiv_right (m := ∞) (by simp)).add h₁)
  exact t.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x (h₂.smul h₃)

omit [IsManifold 𝓘(ℂ,B) 1 S] in
/-- Invariance under simultaneous change of unitary frame of the ambient
connection and the representative. -/
theorem onPlotLine_change (U : A.UnitaryFrames)
    (hi : u x ∈ A.baseSet i) (hj : u x ∈ A.baseSet j)
    (hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x)
    (hr : DifferentiableAt ℝ r x) :
    L.onPlotLine j u (fun y => A.coordChange i j (u y) (r y)) x =
      L.onPlotLine i u r x := by
  let G := A.coordChange i j ∘ u
  have dG : DifferentiableAt ℝ G x :=
    ((A.change_smooth hi hj).comp x hu).contDiffAt.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun y => (G y).restrictScalars ℝ) x :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).differentiableAt.comp x dG
  have hv (v : Y) :
      fderiv ℝ (fun y => G y (r y)) x v =
        G x (fderiv ℝ r x v) + fderiv ℝ G x v (r x) := by
    have hd := hG.hasFDerivAt.clm_apply hr.hasFDerivAt
    have he : fderiv ℝ (fun y => (G y).restrictScalars ℝ) x =
        (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (fderiv ℝ G x) :=
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp x dG.hasFDerivAt).fderiv
    rw [he] at hd
    exact DFunLike.congr_fun hd.fderiv v
  apply ContinuousAlternatingMap.ext
  intro w
  rw [onPlotLine_apply,onPlotLine_apply]
  have eq := DFunLike.congr_fun (L.inPlot_gauge hi hj hu (w 0)) (r x)
  change L.inPlot j u x (w 0) (G x (r x)) =
    G x (L.inPlot i u x (w 0) (r x)) - fderiv ℝ G x (w 0) (r x) at eq
  change (‖G x (r x)‖ ^ 2)⁻¹ • ⟪G x (r x),fderiv ℝ (fun y => G y (r y)) x (w 0) +
    L.inPlot j u x (w 0) (G x (r x))⟫_ℂ = _
  rw [hv, eq, add_assoc, add_sub_cancel, ← map_add]
  have hf (z : E) : G x z = U.rotation i j (u x) z := (U.rotation_apply hi hj z).symm
  rw [hf,hf,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]

/-- Chern curvature on an arbitrary plot computed in a fixed vector
bundle frame using the derivative of the nonzero representative. -/
theorem plot_curvature (hi : u x ∈ A.baseSet i)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u y)
    (hr : ContDiffAt ℝ ∞ r x) (hne : r x ≠ 0) (a b : Y) :
    Subbundles.chernForm ((-1 : ℝ) • coefficient (L.centered i (u x))) (0,r x)
        (D Y B u x a,fderiv ℝ r x a) (D Y B u x b,fderiv ℝ r x b) =
      -Subbundles.chernForm (L.onPlotLine i u r) x a b := by
  let s := u x
  let c := chartAt B s
  let K := L.centered i s
  let q := fun y => (pos (B := B) s u y,r y)
  have h := hu.self_of_nhds
  have hs : u x ∈ c.source := mem_chart_source _ _
  have dp := pos_smooth hs h
  have dq : ContDiffAt ℝ ∞ q x := dp.prodMk hr
  have eq : q x = (0,r x) := by simp only [q,pos,s,sub_self]
  have dK : DifferentiableAt ℝ K 0 := by
    have hd : ContDiffAt ℝ ∞ (inBase L.form i s) (c s + 0) := by
      rw [add_zero]
      exact L.smooth _ s hi
    exact (hd.differentiableAt (by simp)).comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  have hA : DifferentiableAt ℝ (coefficient K) (q x) := by
    rw [eq]
    exact differentiable_coefficient K dK hne
  have hf (v : Y) : fderiv ℝ q x v = (D Y B u x v, fderiv ℝ r x v) := by
    have hp := ((dp.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hr.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ q x = _ at hp
    rw [hp, pos_center h]
    rfl
  have he : lineConnection (pulled K) Prod.snd q =ᶠ[𝓝 x] L.onPlotLine i u r := by
    filter_upwards [hu, h.continuousAt.eventually (c.open_source.eventually_mem hs),
      ((hr.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy hsy hry
    have hp := (((pos_smooth hsy hy).differentiableAt (by simp)).hasFDerivAt.prodMk
      (hry.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    change fderiv ℝ q y = _ at hp
    apply ContinuousAlternatingMap.ext
    intro w
    rw [lineConnection, projectedConnection_apply, onPlotLine_apply, hp, L.inPlot_eq_centered i hsy hy]
    rfl
  have hb := chern_pullback (pulled K) Prod.snd q contDiffAt_snd
    (dq.of_le (by simp)) hA a b
  rw [hf,hf,eq] at hb
  refine hb.trans ?_
  unfold Subbundles.chernForm
  rw [he.extDeriv_eq]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection
