import NonlinearBKNMorphism.Algebra.LieTheory.HomomorphismSheets
import NonlinearBKNMorphism.Algebra.LieTheory.CompactDerivedKillingForm
import NonlinearBKNMorphism.Algebra.LieTheory.IntegrateRealLieHomomorphism
import NonlinearBKNMorphism.Algebra.LieTheory.ConnectedCenterExponentialLattice

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The exponential lattice gives angular coordinates on the connected center.
We compare the centered chart used by the exponential construction with
the identity-chart bracket and differential used by Lie integration.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold LieAlgebra
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

section Translation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma outputSub (g : E → F) (a : F) (x : E) :
    fderiv ℝ (fun y => g y - a) x = fderiv ℝ g x := by
  by_cases h : DifferentiableAt ℝ g x
  · exact (h.hasFDerivAt.sub_const a).fderiv
  · have hn : ¬ DifferentiableAt ℝ (fun y => g y - a) x := by
      intro he
      apply h
      simpa only [sub_add_cancel] using he.add_const a
    rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt h]

private lemma inputShift (g : E → F) (b : E) :
    fderiv ℝ (fun x => g (x+b)) 0 = fderiv ℝ g b := by
  by_cases h : DifferentiableAt ℝ g b
  · have hd : HasFDerivAt g (fderiv ℝ g b) ((0 : E)+b) := by
      rw [zero_add]
      exact h.hasFDerivAt
    have he : HasFDerivAt (fun x : E => x+b) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const b
    exact (hd.comp 0 he).fderiv
  · have hn : ¬ DifferentiableAt ℝ (fun y => g (y+b)) 0 := by
      intro he
      apply h
      have hd : DifferentiableAt ℝ (fun y => g (y+b)) (b-b) := by
        rw [sub_self]
        exact he
      have hi : DifferentiableAt ℝ (fun y : E => y-b) b :=
        differentiableAt_id.sub_const b
      have hc : DifferentiableAt ℝ
          ((fun y : E => g (y+b)) ∘ (fun y : E => y-b)) b := by
        refine DifferentiableAt.comp b ?_ hi
        exact hd
      simpa only [Function.comp_def,sub_add_cancel] using hc
    rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt h]
end Translation

section Charts
variable (E K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [ChartedSpace E K] [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K]

private lemma pointZero : (realFrame E K).pt 0 = 1 := by
  let c := chartAt E (1 : K)
  change c.symm (0 + c 1) = 1
  rw [zero_add]
  exact c.left_inv (mem_chart_source E _)

private lemma pointSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (realFrame E K).pt 0 := by
  let c := chartAt E (1 : K)
  let b := c 1
  have hs : (1 : K) ∈ c.source := mem_chart_source E _
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := by
    apply contMDiffOn_chart_symm
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : E => x+b) 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
  have hb : 0+b ∈ c.target := by rw [zero_add]; exact c.map_source hs
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
    (c.symm ∘ (fun x : E => x+b)) 0
  refine ContMDiffAt.comp 0 ?_ hp
  exact hc.contMDiffAt (c.open_target.mem_nhds hb)

private lemma readSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (realFrame E K).read 1 := by
  let c := chartAt E (1 : K)
  have hs : (1 : K) ∈ c.source := mem_chart_source E _
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := by
    apply contMDiffOn_chart
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : E => y-c 1) (c 1) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
  exact h.comp 1 (hc.contMDiffAt (c.open_source.mem_nhds hs))

/-- The kernel of the derivative of the adjoint action in the centered
chart is the Lie algebra center in the original chart. -/
theorem chartCenter [FiniteDimensional ℝ E] :
    letI := chartLieRing E K
    letI := chartLieAlgebra E K
    ∀ x : E, x ∈ (realFrame E K).center ↔ x ∈ LieAlgebra.center ℝ E := by
  letI := chartLieRing E K
  letI := chartLieAlgebra E K
  let C := realFrame E K
  let b := unitCoord E K
  have he : (fun x : E => C.Ad (C.pt x)) =
      (fun x => adjointCoord ℝ E K (x+b)) := by
    funext x
    let c := chartAt E (1 : K)
    let g := c.symm (x+b)
    let a : E → E := fun z => c (g * c.symm z * g⁻¹)
    change fderiv ℝ (fun z => a (z+b)-b) 0 = fderiv ℝ a b
    rw [outputSub,inputShift]
  intro x
  have e (y : E) : C.ad x y = ⁅x,y⁆ := by
    change fderiv ℝ (fun t : E => C.Ad (C.pt t)) 0 x y =
      fderiv ℝ (adjointCoord ℝ E K) b x y
    rw [he,inputShift]
  have hf : (∀ y : E, ⁅x,y⁆ = 0) ↔ (∀ y : E, ⁅y,x⁆ = 0) := by
    constructor
    · intro h y
      rw [← lie_skew y x,h y,neg_zero]
    · intro h y
      rw [← lie_skew x y,h y,neg_zero]
  have hh : (∀ y : E, C.ad x y = 0) ↔ (∀ y : E, ⁅x,y⁆ = 0) :=
    ⟨fun h y => (e y).symm.trans (h y),fun h y => (e y).trans (h y)⟩
  refine (C.mem_center x).trans (hh.trans ?_)
  first | exact Iff.rfl | exact hf
end Charts

section Parameters
variable {E V W K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

private lemma pullParam (C : Frame K E) {f : V → K} {A : V →L[ℝ] E}
    (h : C.Param f A) (p : W →L[ℝ] V) :
    C.Param (fun x => f (p x)) (A.comp p) := by
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using p.continuous.tendsto 0
  have hd : HasFDerivAt (fun x => C.read (f x)) A (p 0) := by
    rw [map_zero]
    exact h.deriv
  have hs : ContDiffAt ℝ ∞ (fun x => C.read (f x)) (p 0) := by
    rw [map_zero]
    exact h.smooth
  exact ⟨by rw [map_zero,h.zero],h.tend.comp ht,hd.comp 0 p.hasFDerivAt,
    hs.comp 0 p.contDiff.contDiffAt⟩

private lemma homParam (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace V P] [IsManifold 𝓘(ℝ,V) ∞ P] [LieGroup 𝓘(ℝ,V) ∞ P]
    [ChartedSpace E K] [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K]
    (f : P →* K) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f) :
    (realFrame E K).Param (fun v => f ((realFrame V P).pt v))
      (differential V E f) := by
  let C := realFrame E K
  let D := realFrame V P
  have h0 : f (D.pt 0) = 1 := by rw [pointZero V P,map_one]
  have hs : ContDiffAt ℝ ∞ (fun v => C.read (f (D.pt v))) 0 := by
    have hr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.read (f (D.pt 0)) := by
      rw [h0]
      exact readSmooth E K
    exact contMDiffAt_iff_contDiffAt.mp
      (hr.comp 0 ((hf _).comp 0 (pointSmooth V P)))
  have he : fderiv ℝ (fun v => C.read (f (D.pt v))) 0 = differential V E f := by
    let b := unitCoord V P
    let d := unitCoord E K
    let g : V → E := fun x => chartAt E (1 : K) (f ((chartAt V (1 : P)).symm x))
    change fderiv ℝ (fun x => g (x+b)-d) 0 = fderiv ℝ g b
    rw [outputSub,inputShift]
  refine ⟨h0,?_,?_,hs⟩
  · simpa only [Function.comp_def,D,map_one] using
      (hf.continuous.tendsto (1 : P)).comp D.pt_lim
  · rw [← he]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
end Parameters

section Angles

private lemma smoothAngles (r : ℕ) :
    ContDiffAt ℝ ∞ (fun t : Fin r → ℝ => values (torusExp t)) 0 := by
  first
  | exact smooth_torusExp (r := r)
  | exact (smooth_torusExp (r := r)).contDiffAt
  | exact smooth_torusExp (r := r) 0

private lemma angleContinuous (r : ℕ) : Continuous (torusExp (r := r)) := by
  have hv : Continuous (fun t : Fin r → ℝ => values (torusExp t)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ht : Tendsto (fun y : Fin r → ℝ => y-x) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using
        (show Continuous (fun y : Fin r → ℝ => y-x) from
          continuous_id.sub continuous_const).tendsto x
    have hu : Tendsto (fun y => values (torusExp (y-x))) (𝓝 x)
        (𝓝 (values (torusExp (0 : Fin r → ℝ)))) :=
      (smoothAngles r).continuousAt.tendsto.comp ht
    have h0 : values (torusExp (0 : Fin r → ℝ)) = 1 := by
      rw [torusExp_zero] <;> rfl
    rw [h0] at hu
    have hh : Tendsto (fun y => values (torusExp (y-x)) * values (torusExp x))
        (𝓝 x) (𝓝 (1 * values (torusExp x))) := hu.mul tendsto_const_nhds
    have he : (fun y => values (torusExp (y-x)) * values (torusExp x)) =
        (fun y => values (torusExp y)) := by
      funext y
      change values (torusExp (y-x) * torusExp x) = values (torusExp y)
      rw [← torusExp_add,sub_add_cancel]
    rw [he,one_mul] at hh
    exact hh
  have hi : Continuous (fun t : Fin r → ℝ => values ((torusExp t)⁻¹)) := by
    have he : (fun t : Fin r → ℝ => values ((torusExp t)⁻¹)) =
        (fun t => values (torusExp (-t))) := by
      funext t
      have hx := torusExp_add t (-t)
      rw [add_neg_cancel,torusExp_zero] at hx
      exact congrArg values (inv_eq_of_mul_eq_one_right hx.symm)
    rw [he]
    exact hv.comp continuous_neg
  apply continuous_pi
  intro j
  have ha : Continuous (fun t : Fin r → ℝ => ((torusExp t j).val : ℂ)) :=
    (continuous_apply j).comp hv
  have hb : Continuous (fun t : Fin r → ℝ => (((torusExp t j).val⁻¹ : ℂˣ) : ℂ)) :=
    (continuous_apply j).comp hi
  have hc : Continuous (fun t : Fin r → ℝ => (torusExp t j).val) := by
    first
    | exact Units.continuous_iff.mpr ⟨ha,hb⟩
    | exact Units.continuous_iff_coe.mpr ha
    | exact Units.isEmbedding_val₀.isInducing.continuous_iff.mpr ha
  exact hc.subtype_mk (fun t => (torusExp t j).property)

private lemma compactTorus (r : ℕ) : CompactSpace (Torus r) := by
  let s : Set (Fin r → ℝ) := Icc 0 1
  have hc : IsCompact (torusExp '' s) := isCompact_Icc.image (angleContinuous r)
  have hu : torusExp '' s = univ := by
    apply eq_univ_of_forall
    intro z
    let a := turns (values z)
    let n : Fin r → ℤ := fun j => ⌊a j⌋
    let b : Fin r → ℝ := fun j => (n j : ℝ)
    have hb : torusExp b = 1 := (torusExp_kernel b).mpr ⟨n,rfl⟩
    refine ⟨a-b,⟨?_,?_⟩,?_⟩
    · intro j
      exact sub_nonneg.mpr (Int.floor_le (a j))
    · intro j
      exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (a j))).le
    · have he := torusExp_add (a-b) b
      rw [sub_add_cancel,hb,mul_one] at he
      exact he.symm.trans (torusExp_turns z)
  rw [hu] at hc
  exact ⟨hc⟩

private lemma angleParam {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (C : Frame K E) {r : ℕ} {A : Subgroup K}
    (L : (Fin r → ℝ) ≃ₗ[ℝ] C.center) (θ : Torus r ≃* A)
    (hl : ∀ v : E, C.Line v (fun t : ℝ => C.exponential (t • v)))
    (hm : ∀ t, (θ (torusExp t) : K) = C.exponential (L t).val)
    (hs : C.SmoothFromTorus θ) :
    C.Param (fun t => (θ (torusExp t) : K))
      (C.center.subtype.comp L.toLinearMap).toContinuousLinearMap := by
  obtain ⟨H,hH0,hH,he⟩ := hs 1
  have ev : ∀ᶠ w in 𝓝 (1 : Torus r),
      (θ w : K) = C.pt (H (values w)) ∧ C.read (θ w : K) = H (values w) := by
    filter_upwards [he] with w hw
    simpa using hw
  have ht : Tendsto (torusExp (r := r)) (𝓝 0) (𝓝 1) := by
    simpa only [torusExp_zero] using (angleContinuous r).tendsto 0
  have ee := ht.eventually ev
  let α : (Fin r → ℝ) → K := fun t => θ (torusExp t)
  let g : (Fin r → ℝ) → E := fun t => H (values (torusExp t))
  have hv0 : values (torusExp (0 : Fin r → ℝ)) = 1 := by
    rw [torusExp_zero] <;> rfl
  have hH' : ContDiffAt ℝ ∞ H (values (torusExp (0 : Fin r → ℝ))) := by
    rw [hv0]
    exact hH
  have sg : ContDiffAt ℝ ∞ g 0 := hH'.comp 0 (smoothAngles r)
  have sa : ContDiffAt ℝ ∞ (fun t => C.read (α t)) 0 :=
    sg.congr_of_eventuallyEq (ee.mono fun _ hw => hw.2)
  refine ⟨?_,?_,?_,sa⟩
  · rw [torusExp_zero,map_one] <;> rfl
  · have hg0 : g 0 = 0 := by
      change H (values (torusExp (0 : Fin r → ℝ))) = 0
      rw [hv0,hH0]
    have tg : Tendsto g (𝓝 0) (𝓝 0) := by
      simpa only [hg0] using sg.continuousAt.tendsto
    exact (C.pt_lim.comp tg).congr' (ee.mono fun _ hw => hw.1.symm)
  · let d := fderiv ℝ (fun t => C.read (α t)) 0
    have hd : HasFDerivAt (fun t => C.read (α t)) d 0 :=
      (sa.differentiableAt (by simp)).hasFDerivAt
    have eqd : d = (C.center.subtype.comp L.toLinearMap).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      let a : ℝ →L[ℝ] (Fin r → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
      have hd' : HasFDerivAt (fun t => C.read (α t)) d (a 0) := by
        rw [map_zero]
        exact hd
      have hline : HasDerivAt (fun t : ℝ => C.read (α (a t))) (L v).val 0 := by
        have heq : (fun t : ℝ => C.read (α (a t))) =
            (fun t : ℝ => C.read (C.exponential (t • (L v).val))) := by
          funext t
          change C.read (θ (torusExp (t • v)) : K) = _
          rw [hm,map_smul] <;> rfl
        rw [heq]
        exact (hl (L v).val).deriv
      have hh := (hd'.comp 0 a.hasFDerivAt).unique hline.hasFDerivAt
      have h1 : d ((1 : ℝ) • v) = (1 : ℝ) • (L v).val := DFunLike.congr_fun hh 1
      rw [one_smul,one_smul] at h1
      exact h1
    rw [← eqd]
    exact hd
end Angles

section Product

/-- The product group operations are continuous in the subspace topology
of the circle coordinates and the given topology of the second factor. -/
theorem torusProductTopology (r : ℕ) (P : Type*) [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] : IsTopologicalGroup (Torus r × P) := by
  have hv (i : Fin r) : Continuous (fun z : Torus r × P => (z.1 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have hm : Continuous (fun z : (Torus r × P) × (Torus r × P) =>
      z.1.1 * z.2.1) := by
    apply continuous_pi
    intro i
    have h : Continuous (fun z : (Torus r × P) × (Torus r × P) =>
        (z.1.1 i).val * (z.2.1 i).val) :=
      ((hv i).comp continuous_fst).mul ((hv i).comp continuous_snd)
    exact h.subtype_mk (fun z => ((z.1.1 * z.2.1) i).property)
  have hi : Continuous (fun z : Torus r × P => z.1⁻¹) := by
    apply continuous_pi
    intro i
    have hval : Continuous (fun z : Torus r × P => ((z.1 i).val : ℂ)) :=
      Units.continuous_val.comp (hv i)
    have ha : Continuous (fun z : Torus r × P => (((z.1 i).val⁻¹ : ℂˣ) : ℂ)) := by
      first
      | exact (Units.continuous_iff.mp (hv i)).2
      | simpa only [Units.val_inv_eq_inv_val] using
          hval.inv₀ (fun z => (z.1 i).val.ne_zero)
    have hb : Continuous (fun z : Torus r × P =>
        ((((z.1 i).val⁻¹ : ℂˣ)⁻¹ : ℂˣ) : ℂ)) := by
      simpa only [inv_inv] using hval
    have hu : Continuous (fun z : Torus r × P => (z.1 i).val⁻¹) := by
      first
      | exact Units.continuous_iff.mpr ⟨ha,hb⟩
      | exact Units.continuous_iff_coe.mpr ha
      | exact Units.isEmbedding_val₀.isInducing.continuous_iff.mpr ha
    exact hu.subtype_mk (fun z => ((z.1⁻¹) i).property)
  have hs : Continuous (fun z : Torus r × P => z.2) := continuous_snd
  exact {
    continuous_mul := hm.prodMk ((hs.comp continuous_fst).mul (hs.comp continuous_snd))
    continuous_inv := hi.prodMk hs.inv }

/-- Smoothness on the real torus product in its standard translated
angular coordinates. The second factor uses its given real atlas. -/
def SmoothOnTorus (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K P : Type*} [Group K] [TopologicalSpace K] [ChartedSpace E K]
    [Group P] [TopologicalSpace P] [ChartedSpace V P]
    {r : ℕ} (π : Torus r × P →* K) : Prop :=
  ∀ z : Torus r, ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞
    (fun p : (Fin r → ℝ) × P => π (z * torusExp p.1,p.2))

private lemma centerElement {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {x : K} (hx : x ∈ RealCenter.connectedCenter K) :
    x ∈ Subgroup.center K := by
  unfold RealCenter.connectedCenter at hx
  first
  | exact connectedComponentIn_subset _ _ hx
  | exact connectedComponentIn_subset _ hx
  | exact connectedComponentIn_subset hx
  | obtain ⟨y,_,he⟩ := hx
    rw [← he]
    exact y.property
  | exact hx.1

private def multiplyHom {T P K : Type*} [Group T] [Group P] [Group K]
    (u : T →* K) (f : P →* K) (hc : ∀ t, u t ∈ Subgroup.center K) :
    T × P →* K where
  toFun p := u p.1 * f p.2
  map_one' := by
    change u 1 * f 1 = 1
    rw [map_one,map_one,one_mul]
  map_mul' := by
    intro p q
    change u (p.1*q.1) * f (p.2*q.2) = (u p.1 * f p.2) * (u q.1 * f q.2)
    have he := Subgroup.mem_center_iff.mp (hc q.1) (f p.2)
    rw [map_mul,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (u q.1) (f p.2),← mul_assoc (f p.2) (u q.1),he]

private lemma smoothLift (E K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [ChartedSpace E K]
    [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K]
    {r : ℕ} (u : Torus r →* K) (A : (Fin r → ℝ) →L[ℝ] E)
    (h : (realFrame E K).Param (fun t => u (torusExp t)) A) :
    ContMDiff 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞ (fun t => u (torusExp t)) := by
  let C := realFrame E K
  let q : (Fin r → ℝ) → K := fun t => u (torusExp t)
  have d : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞
      (fun t => C.read (q t)) 0 := contMDiffAt_iff_contDiffAt.mpr h.smooth
  have dp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.pt (C.read (q 0)) := by
    have hq : q 0 = 1 := h.zero
    rw [hq,C.read_one]
    exact pointSmooth E K
  have dq : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞ q 0 :=
    (dp.comp 0 d).congr_of_eventuallyEq
      ((h.tend.eventually C.pt_read).mono fun _ he => he.symm)
  intro x
  have dx : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞ q (x-x) := by
    rw [sub_self]
    exact dq
  have ds : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,Fin r → ℝ) ∞
      (fun y => y-x) x := contMDiffAt_iff_contDiffAt.mpr
        (contDiffAt_id.sub contDiffAt_const)
  have dshift : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞
      (q ∘ (fun y : Fin r → ℝ => y-x)) x := by
    refine ContMDiffAt.comp x ?_ ds
    exact dx
  have dc : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞
      (fun _ : Fin r → ℝ => q x) x := contMDiffAt_const
  have dm : ContMDiffAt 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,E) ∞
      (fun y => q (y-x) * q x) x := dshift.mul dc
  have he : (fun y => q (y-x) * q x) = q := by
    funext y
    change u (torusExp (y-x)) * u (torusExp x) = u (torusExp y)
    rw [← map_mul,← torusExp_add,sub_add_cancel]
  rw [he] at dm
  exact dm

/-- Multiply the integrated homomorphism by the exponential-lattice
coordinates of the connected center. The complementary differential is
the precise linear condition used by the inverse function theorem. -/
theorem torusProductCover (E K V P : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [ConnectedSpace K] [ChartedSpace E K]
    [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [ChartedSpace V P] [IsManifold 𝓘(ℝ,V) ∞ P] [LieGroup 𝓘(ℝ,V) ∞ P]
    (f : P →* K) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f)
    (hbij : ∀ (r : ℕ) (L : (Fin r → ℝ) ≃ₗ[ℝ] (realFrame E K).center),
      Function.Bijective (fun p : (Fin r → ℝ) × V =>
        (L p.1).val + differential V E f p.2)) :
    ∃ (r : ℕ) (π : Torus r × P →* K), SmoothOnTorus E V π ∧ FiniteCovering π := by
  let C := realFrame E K
  let D := realFrame V P
  let r := Module.finrank ℝ C.center
  obtain ⟨_,hl,A,L,θ,hA,_,hm,hs,_⟩ := connectedCenterExponentialLattice E K
  let u : Torus r →* K := A.subtype.comp θ.toMonoidHom
  have hz (z : Torus r) : u z ∈ Subgroup.center K := by
    apply centerElement
    rw [← hA]
    exact (θ z).property
  let π := multiplyHom u f hz
  let Z : (Fin r → ℝ) →L[ℝ] E :=
    (C.center.subtype.comp L.toLinearMap).toContinuousLinearMap
  have ht : C.Param (fun t => u (torusExp t)) Z := angleParam C L θ hl hm hs
  refine ⟨r,π,?_,?_⟩
  · intro z
    have g := smoothLift E K u Z ht
    have g' : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞
        (fun p : (Fin r → ℝ) × P => u (torusExp p.1)) := g.comp contMDiff_fst
    have f' : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞
        (fun p : (Fin r → ℝ) × P => f p.2) := hf.comp contMDiff_snd
    change ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞
      (fun p : (Fin r → ℝ) × P => u (z * torusExp p.1) * f p.2)
    simp only [map_mul]
    exact (contMDiff_const.mul g').mul f'
  · letI : CompactSpace (Torus r) := compactTorus r
    let X := (Fin r → ℝ) × V
    let fst : X →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.fst ℝ _ _
    let snd : X →L[ℝ] V := ContinuousLinearMap.snd ℝ _ _
    let M : X →L[ℝ] E := Z.comp fst + (differential V E f).comp snd
    have mb : Function.Bijective M.toLinearMap := hbij r L
    let e : X ≃L[ℝ] E := (LinearEquiv.ofBijective M.toLinearMap mb).toContinuousLinearEquiv
    let p : X → Torus r × P := fun x => (torusExp x.1,D.pt x.2)
    let q : Torus r × P → X := fun y => (turns (values y.1),D.read y.2)
    have hp0 : p 0 = 1 := Prod.ext torusExp_zero (pointZero V P)
    have hp : Tendsto p (𝓝 0) (𝓝 1) := by
      have h1 : Tendsto (torusExp (r := r)) (𝓝 0) (𝓝 1) := by
        simpa only [torusExp_zero] using (angleContinuous r).tendsto 0
      exact (h1.comp (continuous_fst.tendsto (0 : X))).prodMk_nhds
        (D.pt_lim.comp (continuous_snd.tendsto (0 : X)))
    have hq : Tendsto q (𝓝 1) (𝓝 0) := by
      have hturn : Tendsto (turns (r := r)) (𝓝 1) (𝓝 0) := by
        simpa only [turns_one] using (smooth_turns (r := r)).continuousAt.tendsto
      have h1 : Tendsto (fun z : Torus r => turns (values z)) (𝓝 1) (𝓝 0) :=
        hturn.comp (continuous_values.tendsto (1 : Torus r))
      exact (h1.comp (continuous_fst.tendsto (1 : Torus r × P))).prodMk_nhds
        (D.read_lim.comp (continuous_snd.tendsto (1 : Torus r × P)))
    have hr : ∀ᶠ z in 𝓝 (1 : Torus r × P), p (q z) = z := by
      filter_upwards [(continuous_snd.tendsto (1 : Torus r × P)).eventually
        D.pt_read] with z h
      exact Prod.ext (torusExp_turns z.1) h
    letI : IsTopologicalGroup (Torus r × P) := torusProductTopology r P
    refine coverFromParam π C p q hp0 hp hq hr e ?_
    exact C.paramMul (pullParam C ht fst) (pullParam C (homParam V E f hf) snd)

end Product
end ComplexFiberBundle.Algebra.LieGroups.CentralCover
end
