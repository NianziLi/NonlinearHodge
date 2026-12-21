import NonlinearBKNMorphism.Geometry.Correspondence.GraphAtlas

/-!
# Tangent vectors in overlapping base charts

Use a fixed chart around a point to identify nearby tangent spaces with
the tangent space at that point. The matrix of a second coordinate frame
in this identification is the ordinary derivative of a chart transition,
followed by a constant linear map. Its alternating derivative vanishes by
symmetry of the Hessian.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    (e f : OpenPartialHomeomorph S B) (s : S)
    (he : s ∈ e.source) (hf : s ∈ f.source)
    (ce : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e e.source)
    (ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e.symm e.target)
    (cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f f.source)
    (fi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f.symm f.target)

/-- Extend a tangent vector at `s` to a constant vector field in chart `e`. -/
def anchor (z : S) : B →L[ℝ] B :=
  (Global.D B B e.symm (e z)).comp (Global.D B B e s)

/-- Express `f`-coordinate vectors at `z` in the tangent space at `s` using `e`. -/
def transition (z : S) : B →L[ℝ] B :=
  (Global.D B B e.symm (e s)).comp (fderiv ℝ (e ∘ f.symm) (f z))

include he ce ci in
theorem anchor_at : anchor e s s = ContinuousLinearMap.id ℝ B := by
  have hl : e.symm ∘ e =ᶠ[𝓝 s] id :=
    (e.open_source.eventually_mem he).mono fun _ hx => e.left_inv hx
  have h := hl.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp s
    ((ci.contMDiffAt (e.open_target.mem_nhds (e.map_source he))).mdifferentiableAt (by simp))
    ((ce.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)),
    mfderiv_id] at h
  exact h

include he ce ci in
theorem chart_inverse (v : B) :
    Global.D B B e s (Global.D B B e.symm (e s) v) = v := by
  have hy := e.map_source he
  have hl : e ∘ e.symm =ᶠ[𝓝 (e s)] id :=
    (e.open_target.eventually_mem hy).mono fun _ hx => e.right_inv hx
  have h := hl.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hc : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e (e.symm (e s)) := by
    rw [e.left_inv he]
    exact (ce.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hc
    ((ci.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)),
    mfderiv_id] at h
  have hv : Global.D B B e (e.symm (e s)) (Global.D B B e.symm (e s) v) = v :=
    DFunLike.congr_fun h v
  rwa [e.left_inv he] at hv

include he hf ce fi in
theorem change_smooth : ContDiffAt ℝ ∞ (e ∘ f.symm) (f s) := by
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e (f.symm (f s)) := by
    rw [f.left_inv hf]
    exact ce.contMDiffAt (e.open_source.mem_nhds he)
  exact contMDiffAt_iff_contDiffAt.mp
    (hc.comp (f s) (fi.contMDiffAt (f.open_target.mem_nhds (f.map_source hf))))

include he hf ce fi in
theorem change_derivative :
    fderiv ℝ (e ∘ f.symm) (f s) =
      (Global.D B B e s).comp (Global.D B B f.symm (f s)) := by
  have hc : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e (f.symm (f s)) := by
    rw [f.left_inv hf]
    exact (ce.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have h : Global.D B B (e ∘ f.symm) (f s) =
      (Global.D B B e (f.symm (f s))).comp (Global.D B B f.symm (f s)) :=
    mfderiv_comp (f s) hc
      ((fi.contMDiffAt (f.open_target.mem_nhds (f.map_source hf))).mdifferentiableAt (by simp))
  rw [f.left_inv hf] at h
  exact (mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans h

include he hf ce cf fi in
theorem transition_smooth : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) ∞ (transition e f s) s := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ f.symm)) (f s) :=
    (change_smooth e f s he hf ce fi).fderiv_right (by simp)
  let L := ContinuousLinearMap.compL ℝ B B B (Global.D B B e.symm (e s))
  have h := L.contDiff.contDiffAt.comp (f s) hd
  exact (contMDiffAt_iff_contDiffAt.mpr h).comp s
    (cf.contMDiffAt (f.open_source.mem_nhds hf))

include he hf ce ci fi in
theorem transition_point :
    transition e f s s = Global.D B B f.symm (f s) := by
  ext v
  rw [transition, change_derivative e f s he hf ce fi]
  exact DFunLike.congr_fun (anchor_at e s he ce ci) (Global.D B B f.symm (f s) v)

include he hf ce ci fi in
theorem transition_comp :
    ∀ᶠ z in 𝓝 s, (anchor e s z).comp (transition e f s z) = Global.D B B f.symm (f z) := by
  filter_upwards [e.open_source.mem_nhds he, f.open_source.mem_nhds hf] with z hz hz'
  ext v
  change Global.D B B e.symm (e z) (Global.D B B e s
    (Global.D B B e.symm (e s) (fderiv ℝ (e ∘ f.symm) (f z) v))) = _
  rw [chart_inverse e s he ce ci, change_derivative e f z hz hz' ce fi]
  exact DFunLike.congr_fun (anchor_at e z hz ce ci) (Global.D B B f.symm (f z) v)

include he hf ce cf fi in
theorem transition_symm (v w : B) :
    mvfderiv 𝓘(ℝ,B) (transition e f s) s (Global.D B B f.symm (f s) v) w =
      mvfderiv 𝓘(ℝ,B) (transition e f s) s (Global.D B B f.symm (f s) w) v := by
  let L := ContinuousLinearMap.compL ℝ B B B (Global.D B B e.symm (e s))
  have h := change_smooth e f s he hf ce fi
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have d := L.hasFDerivAt.comp (f s) hd.hasFDerivAt
  have eq : mvfderiv 𝓘(ℝ,B) (transition e f s) s =
      (L.comp (fderiv ℝ (fderiv ℝ (e ∘ f.symm)) (f s))).comp (Global.D B B f s) := by
    change mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) ((L ∘ fderiv ℝ (e ∘ f.symm)) ∘ f) s = _
    rw [mfderiv_comp s (mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt)
      ((cf.contMDiffAt (f.open_source.mem_nhds hf)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, d.fderiv]
    rfl
  rw [eq]
  let H := fderiv ℝ (fderiv ℝ (e ∘ f.symm)) (f s)
  let A := Global.D B B e.symm (e s)
  change A (H (Global.D B B f s (Global.D B B f.symm (f s) v)) w) =
    A (H (Global.D B B f s (Global.D B B f.symm (f s) w)) v)
  rw [chart_inverse f s hf cf fi, chart_inverse f s hf cf fi]
  exact congrArg (Global.D B B e.symm (e s)) ((h.isSymmSndFDerivAt (by simp)).eq v w)

end NonlinearBKNMorphism.Graphs.Hamiltonian
