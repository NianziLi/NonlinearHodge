import NonlinearBKNMorphism.Geometry.KahlerFibrations.ExactRealPotential
import NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import NonlinearBKNMorphism.Analysis.Bochner.HermitianSections

/-!
# Passing a Kähler form to the patches used by the global potential theorem

The two manifolds may be the same space with different tangent models.
The form in a patch vanishes off its domain, as required for the
measurable patch convention.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential
open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {Z Y E : Type}
  [TopologicalSpace Z] [ChartedSpace (Coord n) Z] [MeasurableSpace Z]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (e : Z ≃ Y) (he : MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,E) e)
  (hr : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Coord n) e.symm)

local notation "V" => Coord n

open Graphs.Hamiltonian
open private contract from NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric

def param (c : Patch n Z) : V → Y := e ∘ c.param

omit [IsManifold 𝓘(ℂ,V) ∞ Z] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y] in
include he in
theorem param_hol (c : Patch n Z) {x : V} (hx : x ∈ c.dom) :
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,E) (param e c) x :=
  (he _).comp x (c.hol x hx)

omit [IsManifold 𝓘(ℂ,V) ∞ Z] in
include he in
theorem param_smooth (c : Patch n Z) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (param e c) c.dom :=
  smoothOn_of_complex c.openDom (holomorphic_smoothOn c.openDom
    (fun _ hx => (param_hol e he c hx).mdifferentiableWithinAt))

omit [IsManifold 𝓘(ℂ,V) ∞ Z] in
include he in
theorem param_diff (c : Patch n Z) {x : V} (hx : x ∈ c.dom) :
    MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) (param e c) x :=
  ((param_smooth e he c).contMDiffAt (c.openDom.mem_nhds hx)).mdifferentiableAt (by simp)

omit [IsManifold 𝓘(ℂ,V) ∞ Z] in
include he in
theorem param_complex (c : Patch n Z) {x : V} (hx : x ∈ c.dom) (v : V) :
    D V E (param e c) x (Complex.I • v) = Complex.I • D V E (param e c) x v :=
  complexJ_mfderiv (param_hol e he c hx) (param_diff e he c hx) v

include he hr in
theorem param_inj (c : Patch n Z) {x : V} (hx : x ∈ c.dom) :
    Function.Injective (D V E (param e c) x) := by
  obtain ⟨r,h⟩ := c.inverse
  have hs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ r (c.param '' c.dom) := by
    apply smoothOn_of_complex c.openImage
    apply holomorphic_smoothOn c.openImage
    rintro _ ⟨t,ht,rfl⟩
    exact (h t ht).2.mdifferentiableWithinAt
  have hl : (r ∘ e.symm) ∘ param e c =ᶠ[𝓝 x] id := by
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    simp only [param,Function.comp_apply,Equiv.symm_apply_apply,id_eq,(h _ hy).1]
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) (r ∘ e.symm) (param e c x) := by
    have hx' : e.symm (param e c x) ∈ c.param '' c.dom :=
      ⟨x,hx,(e.symm_apply_apply _).symm⟩
    exact ((hs.contMDiffAt (c.openImage.mem_nhds hx')).mdifferentiableAt (by simp)).comp _
      ((smooth_of_complex (holomorphic_smooth hr)).mdifferentiable (by simp) _)
  have hd' := mfderiv_comp x hd (param_diff e he c hx)
  rw [hl.mfderiv_eq,mfderiv_id] at hd'
  exact Function.LeftInverse.injective (g := D E V (r ∘ e.symm) (param e c x))
    (fun v => (DFunLike.congr_fun hd' v).symm)

variable (Ω : TwoForm E Y)

open scoped Classical in
def patched : Forms n Z := fun c x =>
  if x ∈ c.dom then contract (plot Ω (param e c) x) else 0

omit [IsManifold 𝓘(ℂ,V) ∞ Z] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y] in
theorem patched_eq (c : Patch n Z) {x : V} (hx : x ∈ c.dom) :
    patched e Ω c x = contract (plot Ω (param e c) x) := by
  simp only [patched,ite_eq_left hx]

private theorem cyclic {W : V → Coupling.TwoForm V}
    {A : V → Bilinear n} {x : V}
    (hw : DifferentiableAt ℝ W x) (hc : extDeriv W x = 0)
    (ha : DifferentiableAt ℝ A x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ a b : V, W y ![a,b] = A y a b) (i j k : V) :
    fderiv ℝ A x i j k + fderiv ℝ A x j k i + fderiv ℝ A x k i j = 0 := by
  have eval (a b d : V) :
      fderiv ℝ (fun y => W y ![b,d]) x a = fderiv ℝ A x a b d := by
    let L : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) b)
    have h : (fun y => W y ![b,d]) =ᶠ[𝓝 x] L ∘ A := heq.mono fun _ hy => hy b d
    have hL : HasFDerivAt L L (A x) := ContinuousLinearMap.hasFDerivAt _
    rw [h.fderiv_eq,(hL.comp x ha.hasFDerivAt).fderiv]
    rfl
  have h := Coupling.extDeriv_constant_triple _ hw i j k
  have hs : (fun y => W y ![i,k]) = -(fun y => W y ![k,i]) :=
    funext fun y => Coupling.swap_two _ _ _
  rw [hc,hs,fderiv_neg,neg_apply,sub_neg_eq_add,eval,eval,eval] at h
  exact h.symm

include he hr in
theorem patched_kahler (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)
    (hc : ClosedTwo Ω) : Kahler (patched (n := n) e Ω) := by
  constructor
  · intro c
    obtain ⟨hp,hcl⟩ := regularity_plot hΩ.1 c.openDom (param_smooth e he c)
    have hL : ContDiff ℝ ∞ (contract (E := V)) := ContinuousLinearMap.contDiff _
    have hs : ContDiffOn ℝ ∞ (patched e Ω c) c.dom :=
      (hL.comp_contDiffOn hp).congr (fun _ hx => patched_eq e Ω c hx)
    refine ⟨hs,fun x hx => ?_,fun x hx => ⟨?_,?_,?_,?_⟩⟩
    · simp only [patched,ite_eq_right hx]
    · intro v
      rw [patched_eq e Ω c hx]
      exact bilinear_isAlt (plot Ω (param e c) x) v
    · intro a b
      rw [patched_eq e Ω c hx]
      change plot Ω (param e c) x ![Complex.I • a,Complex.I • b] =
        plot Ω (param e c) x ![a,b]
      rw [plot_eval,plot_eval,param_complex e he c hx,param_complex e he c hx]
      exact hΩ.2.1 _ _ _
    · intro a ha
      rw [patched_eq e Ω c hx]
      change 0 < plot Ω (param e c) x ![a,Complex.I • a]
      rw [plot_eval,param_complex e he c hx]
      exact hΩ.2.2 ⟨_,D V E (param e c) x a⟩
        (fun h => ha (param_inj e he hr c hx (h.trans (map_zero _).symm)))
    · apply cyclic ((hp.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp))
        (hcl hc x hx) ((hs.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp))
      filter_upwards [c.openDom.mem_nhds hx] with y hy
      intro a b
      rw [patched_eq e Ω c hy]
      rfl
  · intro c d x g hx hd hg h a b
    rw [patched_eq e Ω c hx,patched_eq e Ω d hd]
    change plot Ω (param e c) x ![a,b] =
      plot Ω (param e d) (g x) ![fderiv ℝ g x a,fderiv ℝ g x b]
    have heq : param e c =ᶠ[𝓝 x] param e d ∘ g := h.mono (fun _ hy => congrArg e hy)
    rw [← eval_comp,← plot_comp Ω (param_diff e he d hd) (hg.restrictScalars ℝ)]
    unfold plot D
    rw [heq.mfderiv_eq,heq.eq_of_nhds]
    rfl

end NonlinearBKNMorphism.Polarized.Potential

