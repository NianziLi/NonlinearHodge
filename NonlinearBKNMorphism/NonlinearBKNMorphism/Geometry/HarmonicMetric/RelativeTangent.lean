import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothBundle
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Comparison with the relative tangent of the first paper

For fiberwise holomorphic coordinates along the section the frame of
the linearized bundle is the differential of the fiber coordinate on
the vertical tangent. Its complex linearity uses the positive eigenspace
convention of `ComplexFiberBundleOver.T10`. The proof differentiates the
coordinate change on the actual fiber slice and uses the right inverse
of the bundle projection to compute the vertical dimension.
-/

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.HarmonicMetric

universe u v w z r

variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  (P : ComplexFiberBundleOver B E X S Y) (u : SmoothSection B E P.f)
  (A : AdaptedAtlas S ι B E)

/-- An atlas of adapted coordinates from the first paper, centered on
the given section, with the same fiber changes as the nonlinear equations. -/
structure Realization where
  chart : ι → Adapted (B := B) (V := E) P.f P.J
  base : ∀ i, (chart i).base = A.baseChart i
  source : ∀ i s, s ∈ (A.baseChart i).source → u.map s ∈ (chart i).total.source
  center : ∀ i s, s ∈ (A.baseChart i).source → ((chart i).total (u.map s)).2 = 0
  transition : ∀ i j s, s ∈ (A.baseChart i).source → s ∈ (A.baseChart j).source →
    ∀ᶠ z in 𝓝 (0:E), A.change i j (A.baseChart i s,z) =
      ((chart j).total ((chart i).total.symm (A.baseChart i s,z))).2

namespace Realization

variable {A P u} (R : Realization P u A)
  {i j : ι} {s : S}

def slice (i : ι) (s : S) (z : E) : X :=
  (R.chart i).total.symm (A.baseChart i s,z)

lemma section_coord (hi : s ∈ (A.baseChart i).source) :
    (R.chart i).total (u.map s) = (A.baseChart i s,0) := by
  apply Prod.ext
  · rw [(R.chart i).projection (u.map s) (R.source i s hi), R.base, u.right]
  · exact R.center i s hi

lemma slice_zero (hi : s ∈ (A.baseChart i).source) :
    R.slice i s 0 = u.map s := by
  unfold slice
  rw [← R.section_coord hi, (R.chart i).total.left_inv (R.source i s hi)]

lemma slice_target (hi : s ∈ (A.baseChart i).source) :
    (A.baseChart i s,(0:E)) ∈ (R.chart i).total.target := by
  rw [← R.section_coord hi]
  exact (R.chart i).total.map_source (R.source i s hi)

lemma slice_diff (hi : s ∈ (A.baseChart i).source) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) (R.slice i s) 0 := by
  have h := (R.chart i).total_inverse.contMDiffAt
    ((R.chart i).total.open_target.mem_nhds (R.slice_target hi))
  have e : ContDiffAt ℝ ∞ (fun z : E => (A.baseChart i s,z)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h.comp 0 e.contMDiffAt).mdifferentiableAt (by simp)

lemma slice_projects (hi : s ∈ (A.baseChart i).source) :
    P.f ∘ R.slice i s =ᶠ[𝓝 0] fun _ => s := by
  have hc : ContinuousAt (fun z : E => (A.baseChart i s,z)) 0 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually ((R.chart i).total.open_target.eventually_mem
    (R.slice_target hi))] with z hz
  have ht := (R.chart i).total.map_target hz
  have he := (R.chart i).projection _ ht
  have hp := (R.chart i).lies_over _ ht
  rw [(R.chart i).total.right_inv hz, R.base] at he
  rw [R.base] at hp
  exact (A.baseChart i).injOn hp hi he.symm

def fromFiber (i : ι) (s : S) : E →ₗ[ℝ] RealT B E (u.map s) :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B × E) (R.slice i s) 0).toLinearMap

lemma fromFiber_vertical (hi : s ∈ (A.baseChart i).source) (a : E) :
    R.fromFiber i s a ∈ verticalSpace B E P.f (u.map s) := by
  have d := mfderiv_comp 0 ((P.smooth _).mdifferentiableAt (by simp)) (R.slice_diff hi)
  have e := (R.slice_projects hi).mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_const, ContinuousLinearMap.comp_zero] at e
  have eq := DFunLike.congr_fun (d.symm.trans e) a
  change mfderiv 𝓘(ℝ,B × E) 𝓘(ℝ,B) P.f (R.slice i s 0) (R.fromFiber i s a) = 0 at eq
  rw [R.slice_zero hi] at eq
  exact eq

lemma coord_deriv (hi : s ∈ (A.baseChart i).source) (hj : s ∈ (A.baseChart j).source)
    (a : E) :
    fiberD (R.chart j).total (u.map s) (R.fromFiber i s a) = A.frame i j s a := by
  have h := ((R.chart j).total_smooth.contMDiffAt
    ((R.chart j).total.open_source.mem_nhds (R.source j s hj))).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ,B × E) 𝓘(ℝ,E)
      (fun x => ((R.chart j).total x).2) (R.slice i s 0) := by
    rw [R.slice_zero hi]
    exact ((contDiffAt_snd (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)).comp _ h
  have d := mfderiv_comp 0 hs (R.slice_diff hi)
  rw [mfderiv_eq_fderiv] at d
  have e : (fun x => ((R.chart j).total x).2) ∘ R.slice i s =ᶠ[𝓝 0]
      fiber (A.change i j) (A.baseChart i s) := (R.transition i j s hi hj).mono fun _ h => h.symm
  have he := e.fderiv_eq (𝕜 := ℝ)
  rw [(A.overlap i j s hi hj).regular.hol.self_of_nhds.fderiv_restrictScalars ℝ] at he
  have eq := (DFunLike.congr_fun d.symm a).trans (DFunLike.congr_fun he a)
  change mfderiv 𝓘(ℝ,B × E) 𝓘(ℝ,E) (fun x => ((R.chart j).total x).2)
    (R.slice i s 0) (R.fromFiber i s a) = A.frame i j s a at eq
  rw [R.slice_zero hi] at eq
  exact eq

def project (i : ι) (s : S) : verticalSpace B E P.f (u.map s) →ₗ[ℝ] E :=
  (fiberD (R.chart i).total (u.map s)).comp (Submodule.subtype _)

lemma project_bijective (hi : s ∈ (A.baseChart i).source) :
    Function.Bijective (R.project i s) := by
  let d := bundleD (B := B) (V := E) P.f (u.map s)
  have hs : Function.Surjective d := fun b => ⟨du u s b, du_right u P.smooth s b⟩
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have hr := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  change Module.finrank ℝ B + Module.finrank ℝ d.ker = Module.finrank ℝ (B × E) at hr
  rw [Module.finrank_prod] at hr
  have hdim := Nat.add_left_cancel hr
  have surj : Function.Surjective (R.project i s) := by
    intro a
    exact ⟨⟨R.fromFiber i s a, R.fromFiber_vertical hi a⟩,
      (R.coord_deriv hi hi a).trans (A.verticalBundle.coordChange_self i s hi a)⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr surj, surj⟩

/-- Complex-linear coordinate evaluation on the actual vertical eigenspace. -/
def evaluate (hi : s ∈ (A.baseChart i).source) : P.T10 (u.map s) →ₗ[ℂ] E where
  toFun a := fiberD (R.chart i).total (u.map s) (vr a.val)
  map_add' a b := map_add _ _ _
  map_smul' c a := by
    obtain ⟨k,hk⟩ := a.property
    change fiberD (R.chart i).total (u.map s) (vr (c • a.val)) =
      c • fiberD (R.chart i).total (u.map s) (vr a.val)
    rw [hk, vr_smul]
    change fiberD (R.chart i).total (u.map s)
      (c.re • k.val - c.im • (-(P.J (u.map s) k).val)) =
      c • fiberD (R.chart i).total (u.map s) k.val
    rw [map_sub, map_smul, smul_neg, map_neg, map_smul,
      (R.chart i).fiber_holomorphic _ (R.source i s hi) k, sub_neg_eq_add,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

def vector (hi : s ∈ (A.baseChart i).source) (a : E) : P.T10 (u.map s) :=
  let k : verticalSpace B E P.f (u.map s) :=
    ⟨R.fromFiber i s a, R.fromFiber_vertical hi a⟩
  ⟨vec k.val ((-P.J (u.map s)) k).val, k, rfl⟩

lemma evaluate_vector (hi : s ∈ (A.baseChart i).source) (hj : s ∈ (A.baseChart j).source)
    (a : E) : R.evaluate hj (R.vector hi a) = A.frame i j s a := R.coord_deriv hi hj a

lemma evaluate_injective (hi : s ∈ (A.baseChart i).source) :
    Function.Injective (R.evaluate hi) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ h
  have he : a = b := (R.project_bijective hi).1 h
  subst b
  rfl

def frameEquiv (hi : s ∈ (A.baseChart i).source) : P.T10 (u.map s) ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (R.evaluate hi) ⟨R.evaluate_injective hi, fun a =>
    ⟨R.vector hi a, (R.evaluate_vector hi hi a).trans
      (A.verticalBundle.coordChange_self i s hi a)⟩⟩

theorem frame_change (hi : s ∈ (A.baseChart i).source) (hj : s ∈ (A.baseChart j).source)
    (a : P.T10 (u.map s)) :
    R.frameEquiv hj a = A.verticalBundle.coordChange i j s (R.frameEquiv hi a) := by
  have e : R.vector hi (R.evaluate hi a) = a := (R.evaluate_injective hi)
    ((R.evaluate_vector hi hi _).trans (A.verticalBundle.coordChange_self i s hi _))
  exact (congrArg (R.evaluate hj) e.symm).trans (R.evaluate_vector hi hj _)

/-- Identification of the constructed bundle's fibers with the pullback
of the first paper's relative holomorphic tangent bundle. -/
def pullbackEquiv (s : S) : P.T10 (u.map s) ≃ₗ[ℂ] A.verticalBundle.Fiber s :=
  R.frameEquiv (A.covers s)

theorem pullback_local (hi : s ∈ (A.baseChart i).source) (a : P.T10 (u.map s)) :
    (A.verticalBundle.localTriv i ⟨s,R.pullbackEquiv s a⟩).2 = R.frameEquiv hi a :=
  (R.frame_change (A.covers s) hi a).symm

end Realization

end NonlinearBKNMorphism.HarmonicMetric
