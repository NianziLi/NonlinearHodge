import NonlinearBKNMorphism.Analysis.Schwarz.RawParallel
import NonlinearBKNMorphism.Analysis.ChernLu.ChernUnitary

/-!
# Unitary tangent gauges on all preferred base charts

The Hermitian form produces a smooth matrix and a local unitary frame.
On overlaps the two Gram matrices agree after the ordinary holomorphic
change of coordinates, expressed in the bases fixed at the chart centres.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Bochner _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

section Auxiliary

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped Classical in
/-- A linear coordinate change, extended by the identity away from the
locus on which the matrix is invertible. -/
def lift (A : V →L[ℂ] V) : V ≃L[ℂ] V :=
  if h : Function.Injective A then
    (LinearEquiv.ofBijective A.toLinearMap
      ⟨h,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h⟩).toContinuousLinearEquiv
  else .refl ℂ V

theorem lift_eq {A : V →L[ℂ] V} (h : Function.Injective A) :
    (lift A).toContinuousLinearMap = A := by
  rw [lift,dite_eq_left h]
  rfl

theorem lift_apply {A : V →L[ℂ] V} (h : Function.Injective A) (v : V) :
    lift A v = A v := DFunLike.congr_fun (lift_eq h) v

theorem lift_hol {A : E → V →L[ℂ] V} {x : E}
    (h : DifferentiableAt ℂ A x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (A y)) :
    DifferentiableAt ℂ (op (lift ∘ A)) x :=
  h.congr_of_eventuallyEq (hi.mono fun _ h' => lift_eq h')

private theorem form_of_injective {A : V →L[ℂ] V} (h : Function.Injective A) :
    ∃ H : Form V, ∀ a b, H.form a b = inner ℂ (A a) (A b) := by
  let F : Vanishing.Vector.MetricFrame V (fun _ : V => V) (OpenPartialHomeomorph.refl V) :=
    { frame := fun _ => (lift A).toLinearEquiv
      smooth := fun _ _ => contDiffOn_const }
  refine ⟨F.gram 0,fun a b => ?_⟩
  change inner ℂ (lift A a) (lift A b) = _
  rw [lift_apply h,lift_apply h]

end Auxiliary

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
    (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "U" => Model E
local notation "c" => chartAt E
local notation "T" => unitary Ω hΩ
local notation "R" => rawMap Ω hΩ

theorem raw_injective (p : M) {x : E} (hx : x ∈ (c p).target) :
    Function.Injective (R p (T p x)) := by
  have hx' : (T p).symm (T p x) ∈ (c p).target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp (Schwarz.rawMetric_isUnit Ω hΩ p hx')).1
  intro a b h
  exact hi (congrArg (fun v => (star (R p (T p x))) v) h)

def tangentMetric (p : M) : LocalMetric U (c p).target where
  pair x v w := inner ℂ (R p (T p x) v) (R p (T p x) w)
  positive _ hx := form_of_injective (raw_injective Ω hΩ p hx)
  smooth v w := by
    intro x hx
    have hx' : (T p).symm (T p x) ∈ (c p).target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
    have hd := (Schwarz.rawMetric_smooth Ω hΩ p hx').comp x
      ((T p).contDiff.contDiffAt.restrict_scalars ℝ)
    have he (y : E) : inner ℂ (R p (T p y) v) (R p (T p y) w) =
        inner ℂ v (rawMetric Ω hΩ p (T p y) w) :=
      (ContinuousLinearMap.adjoint_inner_right (R p (T p y)) v (R p (T p y) w)).symm
    simp_rw [he]
    let L : (U →L[ℂ] U) →L[ℝ] U := (ContinuousLinearMap.apply ℂ U w).restrictScalars ℝ
    have h : ContDiffAt ℝ ∞ (fun y => rawMetric Ω hΩ p (T p y) w) x :=
      L.contDiff.contDiffAt.comp x hd
    exact (ContDiffAt.inner ℂ contDiffAt_const h).contDiffWithinAt

def tangent (p : M) : E → U ≃L[ℂ] U := (tangentMetric Ω hΩ p).J (c p).open_target

theorem tangent_smooth (p : M) (x : E) (hx : x ∈ (c p).target) :
    ContDiffAt ℝ ∞ (op (tangent Ω hΩ p)) x :=
  (tangentMetric Ω hΩ p).regular _ x hx

def baseChange (p q : M) (x : E) : U →L[ℂ] U :=
  (T q).toContinuousLinearMap.comp ((fderiv ℂ (Frame.transition (c q) p) x).comp
    (T p).symm.toContinuousLinearMap)

variable {p q : M}

theorem raw_change {x : E} (hx : x ∈ (c p).target) (hq : (c p).symm x ∈ (c q).source)
    (v : U) :
    R q (T q (Frame.transition (c q) p x)) (baseChange Ω hΩ p q x v) = R p (T p x) v := by
  have he : fderiv ℂ (Frame.transition (c q) p) x =
      (chartD q ((c p).symm x)).comp (backD p x) := by
    have hd := mfderiv_comp x (chart_hol q hq) (symm_hol p hx)
    rw [mfderiv_eq_fderiv] at hd
    exact hd
  unfold baseChange
  rw [he]
  change R q (position Ω hΩ q ((c p).symm x))
    (T q (chartD q ((c p).symm x) (backD p x ((T p).symm v)))) = _
  rw [rawMap_apply Ω hΩ q _ hq]
  simp only [rawMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem baseChange_inj {x : E} (hx : x ∈ (c p).target) (hq : (c p).symm x ∈ (c q).source) :
    Function.Injective (baseChange Ω hΩ p q x) := by
  intro v w h
  apply raw_injective Ω hΩ p hx
  rw [← raw_change Ω hΩ hx hq, ← raw_change Ω hΩ hx hq w, h]

theorem tangent_overlap {x : E} (hx : x ∈ (c p).target) (hq : (c p).symm x ∈ (c q).source)
    (v w : U) :
    inner ℂ (tangent Ω hΩ p x v) (tangent Ω hΩ p x w) =
      inner ℂ (tangent Ω hΩ q (Frame.transition (c q) p x) (baseChange Ω hΩ p q x v))
        (tangent Ω hΩ q (Frame.transition (c q) p x) (baseChange Ω hΩ p q x w)) := by
  have hy : Frame.transition (c q) p x ∈ (c q).target := (c q).map_source hq
  rw [tangent, tangent, LocalMetric.gram _ _ x hx, LocalMetric.gram _ _ _ hy]
  simp only [tangentMetric,raw_change Ω hΩ hx hq]

theorem baseChange_hol {x : E} (hx : x ∈ (c p).target) (hq : (c p).symm x ∈ (c q).source) :
    DifferentiableAt ℂ (op (lift ∘ baseChange Ω hΩ p q)) x := by
  let D := (c p).target ∩ (c p).symm ⁻¹' (c q).source
  have ho : IsOpen D := (c p).isOpen_inter_preimage_symm (c q).open_source
  have hn := ho.mem_nhds (show x ∈ D from ⟨hx,hq⟩)
  have hs : DifferentiableOn ℂ (Frame.transition (c q) p) D :=
    fun y hy => (mdifferentiableAt_iff_differentiableAt.mp
      ((chart_hol q hy.2).comp y (symm_hol p hy.1))).differentiableWithinAt
  have ht := (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho hs).contDiffAt hn
  apply lift_hol
  · exact (differentiableAt_const _).clm_comp
      (((ht.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_comp
        (differentiableAt_const _))
  exact Filter.Eventually.mono hn fun y hy => baseChange_inj Ω hΩ hy.1 hy.2

end NonlinearBKNMorphism.ChernLu.HomChart

