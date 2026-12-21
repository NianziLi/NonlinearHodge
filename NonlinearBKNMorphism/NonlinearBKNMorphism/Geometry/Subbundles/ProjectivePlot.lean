import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveConnection
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorRegular

/-!
# Connection forms on real plots

The inhomogeneous transformation rule on a plot follows from the actual
change of frame in a vector bundle. A fixed chart in the base can be
used throughout a neighbourhood of a parameter.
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

def inPlot (i : ι) (u : Y → S) (x : Y) : Y →L[ℝ] E →L[ℂ] E :=
  (L.form i (u x)).comp (D Y B u x)

def pos (s : S) (u : Y → S) (y : Y) := chartAt B s (u y) - chartAt B s s

omit [IsManifold 𝓘(ℂ,B) 1 S] in
theorem pos_smooth {s : S} (hs : u x ∈ (chartAt B s).source)
    (hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x) :
    ContDiffAt ℝ ∞ (pos (B := B) s u) x := by
  have d : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B s) (u x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt B s).open_source.mem_nhds hs)
  exact (d.comp x hu).contDiffAt.sub contDiffAt_const

omit [IsManifold 𝓘(ℂ,B) 1 S] in
theorem pos_center (hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x) :
    fderiv ℝ (pos (u x) u) x = D Y B u x := by
  let c := chartAt B (u x)
  have d : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (u x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have he : D B B c (u x) = ContinuousLinearMap.id ℝ B :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := u x)
  have hf := mfderiv_comp x (d.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hf
  change fderiv ℝ (fun y => (c ∘ u) y - c (u x)) x = _
  rw [fderiv_sub_const]
  exact hf.trans ((congrArg (fun M : B →L[ℝ] B => M.comp (D Y B u x)) he).trans rfl)

theorem inPlot_eq_centered (i : ι) {s : S} (hs : u x ∈ (chartAt B s).source)
    (hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x) :
    L.inPlot i u x = (L.centered i s (pos s u x)).comp (fderiv ℝ (pos (B := B) s u) x) := by
  let c := chartAt B s
  have d : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (u x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have dc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm ((c ∘ u) x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  have h : c.symm ∘ (c ∘ u) =ᶠ[𝓝 x] u := by
    filter_upwards [hu.continuousAt.eventually (c.open_source.eventually_mem hs)] with y hy
    exact c.left_inv hy
  have hf := mfderiv_comp x (dc.mdifferentiableAt (by simp))
    ((d.comp x hu).mdifferentiableAt (by simp))
  rw [h.mfderiv_eq, mfderiv_eq_fderiv] at hf
  have eq : D Y B u x = (D B B c.symm (c (u x))).comp (fderiv ℝ (c ∘ u) x) := hf
  have h₁ : c s + pos s u x = c (u x) := add_sub_cancel _ _
  have h₂ : fderiv ℝ (pos (B := B) s u) x = fderiv ℝ (c ∘ u) x :=
    fderiv_sub_const (c (s)) (f := c ∘ u)
  change (L.form i (u x)).comp _ = (inBase L.form i s (c s + pos s u x)).comp _
  rw [h₁,h₂,eq]
  dsimp only [inBase]
  rw [(base_change s (c.map_source hs)).1, (chartAt B s).left_inv hs]
  rfl

theorem inPlot_smooth (hi : u x ∈ A.baseSet i)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u y) :
    ContDiffAt ℝ ∞ (L.inPlot i u) x := by
  let c := chartAt B (u x)
  have h := hu.self_of_nhds
  have d := pos_smooth (mem_chart_source B (u x)) h
  have hd : ContDiffAt ℝ ∞ (L.centered i (u x)) (pos (u x) u x) := by
    have hp : ContDiffAt ℝ ∞ (inBase L.form i (u x))
        (c (u x) + pos (u x) u x) := by
      simp only [pos, sub_self, add_zero]
      exact L.smooth _ _ hi
    exact hp.comp _ (contDiffAt_const.add contDiffAt_id)
  apply ((hd.comp x d).clm_comp (d.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq
  filter_upwards [hu,h.continuousAt.eventually
    (c.open_source.eventually_mem (mem_chart_source _ _))] with y hy hs
  exact L.inPlot_eq_centered i hs hy

omit [IsManifold 𝓘(ℂ,B) 1 S] in
theorem inPlot_gauge (hi : u x ∈ A.baseSet i) (hj : u x ∈ A.baseSet j)
    (hu : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,B) ∞ u x) (v : Y) :
    let G := A.coordChange i j ∘ u
    (L.inPlot j u x v).comp (G x) =
      (G x).comp (L.inPlot i u x v) - fderiv ℝ G x v := by
  let c := chartAt B (u x)
  have hs : u x ∈ c.source := mem_chart_source _ _
  have d : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (u x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have h : A.transition i j (u x) ∘ (c ∘ u) =ᶠ[𝓝 x] A.coordChange i j ∘ u := by
    filter_upwards [hu.continuousAt.eventually (c.open_source.eventually_mem hs)] with y hy
    exact congrArg (A.coordChange i j) (c.left_inv hy)
  have hp : fderiv ℝ (c ∘ u) x = D Y B u x := by
    have hh := pos_center hu
    unfold pos at hh
    rw [fderiv_sub_const] at hh
    exact hh
  have hf : DifferentiableAt ℝ (A.transition i j (u x)) ((c ∘ u) x) :=
    (A.transition_smooth hi hj).differentiableAt (by simp)
  have he := (L.gauge i j (u x) hi hj (D Y B u x v)).self_of_nhds
  rw [inBase_center, inBase_center, A.transition_center] at he
  dsimp only
  rw [← h.fderiv_eq, fderiv_comp x hf ((d.comp x hu).contDiffAt.differentiableAt (by simp)),hp]
  exact he

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection
