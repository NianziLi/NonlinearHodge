import NonlinearBKNMorphism.Geometry.Subbundles.GaugeForms

/-!
# Centered tests for the subbundle equations

It suffices to check one real base chart at each point. The second
derivative of a change of coordinates cancels in the alternating
difference. This also applies to vector-valued one-forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix Bochner Coupling.Global Filter
open scoped Matrix Matrix.Norms.Elementwise Manifold Topology ContDiff

section Forms
variable {B S E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pullback (A : B → B →L[ℝ] E) (p : B → B) (y : B)
    (hp : ContDiffAt ℝ ∞ p y) (hA : ContDiffAt ℝ 1 A (p y)) :
    let F := fun z => (A (p z)).comp (fderiv ℝ p z)
    ContDiffAt ℝ 1 F y ∧ ∀ v w,
      fderiv ℝ F y v w - fderiv ℝ F y w v =
        fderiv ℝ A (p y) (fderiv ℝ p y v) (fderiv ℝ p y w) -
        fderiv ℝ A (p y) (fderiv ℝ p y w) (fderiv ℝ p y v) := by
  have d := hp.differentiableAt (by simp)
  have dd := hp.fderiv_right (m := 1) (by simp)
  have da := hA.differentiableAt one_ne_zero
  have e : ∀ v w, fderiv ℝ (fun z => (A (p z)).comp (fderiv ℝ p z)) y v w =
      A (p y) (fderiv ℝ (fderiv ℝ p) y v w) +
      fderiv ℝ A (p y) (fderiv ℝ p y v) (fderiv ℝ p y w) := by
    intro v w
    erw [fderiv_clm_comp (da.comp y d) (dd.differentiableAt one_ne_zero), fderiv_comp y da d]
    rfl
  refine ⟨(hA.comp y (hp.of_le (by simp))).clm_comp dd, ?_⟩
  intro v w
  rw [e, e, (hp.isSymmSndFDerivAt (by simp)).eq v w, add_sub_add_left_eq_sub]

variable [IsManifold 𝓘(ℝ,B) ∞ S]

def CenteredAt (f : S → B →L[ℝ] E) (s : S) : Prop :=
  ContDiffAt ℝ 1 (localForm f (chartAt B s)) (chartAt B s s)

theorem centered_change (f : S → B →L[ℝ] E) (c : OpenPartialHomeomorph S B)
    (hc : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target)
    (y : B) (hy : y ∈ c.target) (h : CenteredAt f (c.symm y)) :
    ContDiffAt ℝ 1 (localForm f c) y ∧ ∀ v w,
      exterior f c y v w = exterior f (chartAt B (c.symm y)) (chartAt B (c.symm y) (c.symm y))
        (D B B c.symm y v) (D B B c.symm y w) := by
  let s := c.symm y
  let e := chartAt B s
  let p := e ∘ c.symm
  have hs : c.symm y ∈ e.source := mem_chart_source _ _
  have he : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e e.source := contMDiffOn_chart
  have hi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hcy := hc.contMDiffAt (c.open_target.mem_nhds hy)
  have hp : ContDiffAt ℝ ∞ p y := contMDiffAt_iff_contDiffAt.mp
    ((he.contMDiffAt (e.open_source.mem_nhds hs)).comp y hcy)
  have dp : fderiv ℝ p y = D B B c.symm y := by
    have de : D B B e (c.symm y) = ContinuousLinearMap.id ℝ B :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)
    have d := mfderiv_comp y ((he.contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)) (hcy.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at d
    exact d.trans ((congrArg (fun L : B →L[ℝ] B => L.comp (D B B c.symm y)) de).trans rfl)
  have eq : localForm f c =ᶠ[𝓝 y] fun z => (localForm f e (p z)).comp (fderiv ℝ p z) := by
    filter_upwards [c.open_target.mem_nhds hy,
      (c.continuousAt_symm hy).preimage_mem_nhds (e.open_source.mem_nhds hs)] with z hz hez
    change c.symm z ∈ e.source at hez
    have hcp : ContDiffAt ℝ ∞ p z := contMDiffAt_iff_contDiffAt.mp
      ((he.contMDiffAt (e.open_source.mem_nhds hez)).comp z
        (hc.contMDiffAt (c.open_target.mem_nhds hz)))
    have heq : e.symm ∘ p =ᶠ[𝓝 z] c.symm :=
      ((c.continuousAt_symm hz).eventually (e.open_source.eventually_mem hez)).mono
        fun _ hu => e.left_inv hu
    have e' := heq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
    rw [mfderiv_comp z ((hi.contMDiffAt (e.open_target.mem_nhds
      (e.map_source hez))).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr (hcp.differentiableAt (by simp))),
      mfderiv_eq_fderiv] at e'
    have ep : e.symm (p z) = c.symm z := e.left_inv hez
    unfold localForm
    rw [ep, ContinuousLinearMap.comp_assoc]
    exact congrArg (fun L : B →L[ℝ] B => (f (c.symm z)).comp L) e'.symm
  have a := pullback (localForm f e) p y hp h
  refine ⟨a.1.congr_of_eventuallyEq eq, fun v w => ?_⟩
  unfold exterior
  rw [eq.fderiv_eq, a.2 v w, dp]
  rfl

theorem regularAt_iff (f : S → B →L[ℝ] E) (s : S) :
    RegularAt f s ↔ CenteredAt f s := by
  constructor
  · intro h
    exact h _ contMDiffOn_chart_symm _ ((chartAt B s).map_source (mem_chart_source _ _))
      ((chartAt B s).left_inv (mem_chart_source _ _))
  · rintro h c hc y hy rfl
    exact (centered_change f c hc y hy h).1

end Forms

namespace Gauges
variable {B S U V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (H : Gauges B S U V)

/-- Both equations can be checked at the centers of the base charts,
using only pairs v, Iv. -/
theorem harmonic_of_centered
    (hC : ∀ i s, s ∈ H.patch i → ∀ v,
      Hitchin (H.A i s v) (H.T i s v)
        (exterior (H.connection i) (chartAt B s) (chartAt B s s) v (I • v)))
    (hT : ∀ i s, s ∈ H.patch i → ∀ v,
      HolomorphicField (H.A i s v) (H.T i s v)
        (exterior (H.field i) (chartAt B s) (chartAt B s s) v (I • v))) :
    H.Harmonic := by
  refine ⟨hC, ?_⟩
  intro i c hc y hy hi v w h
  have h₁ : CenteredAt (H.field i) (c.symm y) := (regularAt_iff _ _).mp (H.smoothT i _ hi)
  rw [(centered_change _ c hc y hy h₁).2 v w, h]
  exact hT i _ hi _

end Gauges
end NonlinearBKNMorphism.Subbundles.Adapted
