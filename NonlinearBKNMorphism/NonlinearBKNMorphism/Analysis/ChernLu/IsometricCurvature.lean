import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricToledo
import Batteries.Tactic.OpenPrivate

/-!
# Holomorphic isometries and curvature bounds

Compare the Levi forms of the same squared length written in two
normal frames, using a constant vector in the source frame. The
derivative of its image contributes a nonnegative squared norm.
Only this direction is needed to transport the lower bound for
the negative of the holomorphic sectional curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff

open private entry_diag from NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric

namespace Isometry

section Plane

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : B}
    {G H : V → V →L[ℝ] V} {u a : B → V}

private theorem second_eq {f g : B → ℝ} (h : f =ᶠ[𝓝 x] g) (X : B) :
    second f x X = second g x X := by
  have he : dir f X =ᶠ[𝓝 x] dir g X := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    exact DFunLike.congr_fun hz.fderiv_eq X
  exact DFunLike.congr_fun he.fderiv_eq X

private theorem plane_eq (hG : NormalAt G (u x)) (hu : ContDiffAt ℂ 2 u x)
    (ha : ContDiffAt ℂ 2 a x) (X : B) :
    let h := fun z => (inner ℂ (G (u z) (a z)) (a z)).re
    (second h x X + second h x (I • X)) / 2 =
      2 * ‖dir a X x‖ ^ 2 + fiberTerm G (u x) (fderiv ℂ u x X) (a x) := by
  have hh := entry_diag (H := fun _ => 1) contDiffAt_const (by simp) rfl
    hG hu ha X
  have he : dir u X x = fderiv ℂ u x X := by
    rw [dir,((hu.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [he] at hh
  have hz : plane (fun _ : B => 1) x X = 0 := by
    have h₀ (v : B) : dir (fun _ : B => (1:ℂ)) v = fun _ => 0 := by
      funext z
      simp [dir]
    simp only [plane,second,h₀]
    simp [dir]
  rw [hz,zero_mul,zero_re,zero_add] at hh
  have h₁ : entry (fun _ => 1) G u a a = fun z => (inner ℂ (G (u z) (a z)) (a z)).re := by
    funext z
    simp [entry]
  rw [h₁] at hh
  exact hh

theorem compare (U : B ≃L[ℂ] V) (v : V) (hG : NormalAt G (U x)) (hH : NormalAt H (u x))
    (hu : ContDiffAt ℂ 2 u x) (ha : ContDiffAt ℂ 2 a x)
    (he : ∀ᶠ z in 𝓝 x, inner ℂ (G (U z) v) v = inner ℂ (H (u z) (a z)) (a z)) :
    fiberTerm H (u x) (fderiv ℂ u x (U.symm v)) (a x) ≤ fiberTerm G (U x) v v := by
  let X := U.symm v
  have h₀ := plane_eq (u := U) (a := fun _ => v) hG U.contDiff.contDiffAt contDiffAt_const X
  have h₁ := plane_eq hH hu ha X
  have h₂ : (fun z => (inner ℂ (G (U z) v) v).re) =ᶠ[𝓝 x]
      (fun z => (inner ℂ (H (u z) (a z)) (a z)).re) :=
    he.mono fun _ hz => congrArg Complex.re hz
  dsimp only at h₀ h₁
  rw [second_eq h₂,second_eq h₂,h₁,U.hasFDerivAt.fderiv] at h₀
  have hd : dir (fun _ : B => v) X x = 0 := by simp [dir]
  have hx : U.toContinuousLinearMap X = v := U.apply_symm_apply v
  rw [hd,hx,norm_zero] at h₀
  change fiberTerm H (u x) (fderiv ℂ u x X) (a x) ≤ _
  nlinarith [sq_nonneg ‖dir a X x‖]

end Plane

section Chart

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (η : Subfibrations.TwoForm B S) (hη : Subfibrations.Hermitian (baseComplex B S) η)

local notation "cc" => chartAt B
local notation "U" => unitary η hη
local notation "F" => canonicalFiber η hη

variable (g : S → S) (hg : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B) g) (s : S)

def image (z : B) : Model B := position η hη (g s) (g ((cc s).symm z))

theorem image_center : image η hη g s (cc s s) = position η hη (g s) (g s) := by
  rw [image,(cc s).left_inv (mem_chart_source B s)]

include hg in
theorem image_hol (n : ℕ∞ω) : ContDiffAt ℂ n (image η hη g s) (cc s s) := by
  have ht := (hg s).continuousAt.tendsto.comp (near_center (B := B) s)
  have hd : ∀ᶠ x in 𝓝 (cc s s), DifferentiableAt ℂ (image η hη g s) x := by
    filter_upwards [in_target (B := B) s,ht.eventually
      ((cc (g s)).open_source.mem_nhds (mem_chart_source _ _))] with x hx hy
    exact (U (g s)).differentiableAt.comp x
      (mdifferentiableAt_iff_differentiableAt.mp
        ((chart_hol (g s) hy).comp x ((hg _).comp x (symm_hol s hx))))
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hd
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (image η hη g s) W from
      fun x h => (show DifferentiableAt ℂ _ _ from hW h).differentiableWithinAt)
  exact (ha _ hx).contDiffAt

include hg in
theorem image_deriv {z : B} (hz : z ∈ (cc s).target)
    (ht : g ((cc s).symm z) ∈ (cc (g s)).source) (v : B) :
    fderiv ℂ (image η hη g s) z v = U (g s) (chartD (g s) (g ((cc s).symm z))
      (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g ((cc s).symm z) (backD s z v))) := by
  have hc := symm_hol s hz
  have hp := hg ((cc s).symm z)
  let w := cc (g s) ∘ g ∘ (cc s).symm
  have hw : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) w z := (chart_hol (g s) ht).comp z (hp.comp z hc)
  have hm := mfderiv_comp z (f := g ∘ (cc s).symm) (chart_hol (g s) ht) (hp.comp z hc)
  rw [mfderiv_eq_fderiv (f := w),mfderiv_comp z hp hc] at hm
  change fderiv ℂ (U (g s) ∘ w) z v = _
  rw [((U (g s)).hasFDerivAt.comp z
    (mdifferentiableAt_iff_differentiableAt.mp hw).hasFDerivAt).fderiv]
  exact congrArg (U (g s)) (DFunLike.congr_fun hm v)

def column (v : Model B) (z : B) : Model B :=
  (F).Q (g s) (image η hη g s z) (fderiv ℂ (image η hη g s) z
    ((U s).symm (Ring.inverse ((F).Q s (U s z)) v)))

include hg in
theorem column_hol (v : Model B) : ContDiffAt ℂ 2 (column η hη g s v) (cc s s) := by
  have hp := image_hol η hη g hg s 2
  have hq : ContDiffAt ℂ 2 ((F).Q (g s)) (image η hη g s (cc s s)) := by
    rw [image_center]
    exact (F).hol _
  have hs := inverse_hol ((F).hol s) (show (F).Q s (position η hη s s) = 1 from (F).center s)
  have ht := hs.comp (cc s s) (f := U s) (U s).contDiff.contDiffAt
  have hd := (image_hol η hη g hg s 3).fderiv_right (m := 2) (by norm_num)
  exact (hq.comp _ hp).clm_apply
    (hd.clm_apply ((U s).symm.contDiff.contDiffAt.comp _
      (ht.clm_apply (contDiffAt_const (c := v)))))

theorem column_center (v : Model B) :
    column η hη g s v (cc s s) = fderiv ℂ (image η hη g s) (cc s s) ((U s).symm v) := by
  unfold column
  rw [image_center,(F).center,show U s (cc s s) = position η hη s s from rfl,(F).center,
    show (ContinuousLinearMap.id ℂ (Model B)) = 1 from rfl,Ring.inverse_one]
  rfl

variable (hi : ∀ (t : S) (v : B),
    ‖unitary η hη (g t) (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g t v)‖ = ‖unitary η hη t v‖)

set_option maxHeartbeats 850000 in
include hg hi in
theorem column_gram (v : Model B) : ∀ᶠ z in 𝓝 (cc s s),
    inner ℂ ((F).G s (U s z) v) v =
      inner ℂ ((F).G (g s) (image η hη g s z) (column η hη g s v z))
        (column η hη g s v z) := by
  let Q := (F).Q s
  have ht := near_center (B := B) s
  have hu := (hg s).continuousAt.tendsto.comp ht
  have hq : ∀ᶠ z in 𝓝 (cc s s), IsUnit (Q (U s z)) :=
    (U s).continuousAt.eventually
      (unit_near ((F).hol s).continuousAt (show Q (position η hη s s) = 1 from (F).center s))
  filter_upwards [in_target (B := B) s,hq,ht.eventually ((F).gram s),
    hu.eventually ((F).gram (g s)),hu.eventually
      ((cc (g s)).open_source.mem_nhds (mem_chart_source B (g s)))] with z hz hunit ha hb hc
  let t := (cc s).symm z
  let b := (U s).symm (Ring.inverse (Q (U s z)) v)
  let w := backD s z b
  let w' : B := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g t w
  have ht' : cc s t = z := (cc s).right_inv hz
  have hx : position η hη s t = U s z := congrArg (U s) ht'
  have hw : chartD s t w = b := by
    have h := Curve.chart_back s t ((cc s).map_target hz) b
    rw [ht'] at h
    exact h
  have h₀ : tangentChange η hη Q s t w = v := by
    change Q (position η hη s t) (U s (chartD s t w)) = v
    rw [hx,hw]
    unfold b
    rw [(U s).apply_symm_apply]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) v
  have h₁ : column η hη g s v z = tangentChange η hη ((F).Q (g s)) (g s) (g t) w' := by
    rw [column,image_deriv η hη g hg s hz hc]
    rfl
  have h₂ : inner ℂ (U t w) (U t w) = inner ℂ (U (g t) w') (U (g t) w') := by
    have hw' : ‖U (g t) w'‖ = ‖U t w‖ := hi t w
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hw']
  have h₃ := (ha w w).trans (h₂.trans (hb w' w').symm)
  change inner ℂ ((F).G s (position η hη s t) (tangentChange η hη Q s t w))
    (tangentChange η hη Q s t w) = _ at h₃
  rw [hx,h₀] at h₃
  rw [h₁]
  exact h₃

include hg hi in
theorem column_norm (v : Model B) : ‖column η hη g s v (cc s s)‖ = ‖v‖ := by
  have e := (column_gram η hη g hg s hi v).self_of_nhds
  rw [image_center,show U s (cc s s) = position η hη s s from rfl,
    ((F).normal s).value,((F).normal (g s)).value] at e
  simp only [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K] at e
  have h := congrArg Complex.re e
  change ((‖v‖ : ℂ)^2).re = ((‖column η hη g s v (cc s s)‖ : ℂ)^2).re at h
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at h
  nlinarith [norm_nonneg v,norm_nonneg (column η hη g s v (cc s s))]

include hg hi in
theorem curvature (hd : Subfibrations.ClosedTwo η) (v : Model B) :
    ∃ w : Model B, ‖w‖ = ‖v‖ ∧
      (Kahler.rawTensor η hη hd (g s)).K w w ≤ (Kahler.rawTensor η hη hd s).K v v := by
  let w := column η hη g s v (cc s s)
  refine ⟨w,column_norm η hη g hg s hi v,?_⟩
  have hG : NormalAt ((F).G (g s)) (image η hη g s (cc s s)) := by
    rw [image_center]
    exact (F).normal _
  have h := compare (U s) v ((F).normal s) hG (image_hol η hη g hg s 2)
    (column_hol η hη g hg s v) (column_gram η hη g hg s hi v)
  rw [← column_center,image_center] at h
  have h' : FiberFrame.curvature η hη (F) (g s) w w ≤ FiberFrame.curvature η hη (F) s v v := h
  rw [curvature_identity η hη hd,curvature_identity η hη hd] at h'
  linarith

theorem norm_preserved (hs : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ g)
    (hc : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B) g)
    (he : ∀ y v w, val η (g y) ![D B B g y v,D B B g y w] = val η y ![v,w])
    (t : S) (v : B) :
    ‖U (g t) (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g t v)‖ = ‖U t v‖ := by
  have eq (u : B) : D B B g t u = mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g t u := by
    let f := cc (g t) ∘ g ∘ (cc t).symm
    have hw : DifferentiableWithinAt ℂ f (Set.range (id : B → B)) (cc t t) :=
      (hc t).differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id,differentiableWithinAt_univ] at hw
    unfold D mfderiv
    rw [ite_eq_left (hs.mdifferentiable (by simp) t),ite_eq_left (hc t)]
    change fderivWithin ℝ f (Set.range (id : B → B)) (cc t t) u =
      fderivWithin ℂ f (Set.range (id : B → B)) (cc t t) u
    rw [Set.range_id,fderivWithin_univ,fderivWithin_univ,(hw.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  let L : B →L[ℂ] B := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) g t
  have h := he t v (I • v)
  rw [eq,eq] at h
  change val η (g t) ![L v,L (I • v)] = val η t ![v,I • v] at h
  rw [map_smul,← unitary_norm η hη,← unitary_norm η hη] at h
  change ‖U (g t) (L v)‖ = ‖U t v‖
  nlinarith [norm_nonneg (U (g t) (L v)),norm_nonneg (U t v)]

end Chart
end Isometry
end NonlinearBKNMorphism.ChernLu.Normal
