import NonlinearBKNMorphism.Geometry.AssociatedBundles.ConnectionWirtingerAlgebra

noncomputable section
open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.AssociatedCharts231
universe u v w
attribute [local instance] realModel
attribute [local instance] modelTower
attribute [local instance] Submersion.underlyingRealManifold

/-! The kernel as velocities of curves of transformations acting trivially. -/

section Curves

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem locallyFlat (f : ℝ → V) (x : ℝ)
    (h : ∀ᶠ t in 𝓝 x, HasDerivAt f 0 t) : ∀ᶠ t in 𝓝 x, f t = f x := by
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff_ball.mp h
  have d : ∀ t ∈ Metric.ball x r,DifferentiableAt ℝ f t :=
    fun t ht => (hd t ht).differentiableAt
  have b : ∀ t ∈ Metric.ball x r,‖deriv f t‖ ≤ (0 : ℝ) := by
    intro t ht
    simp only [(hd t ht).deriv,norm_zero,le_refl]
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  have e := (convex_ball x r).norm_image_sub_le_of_norm_deriv_le d b
    (Metric.mem_ball_self hr) ht
  rw [zero_mul] at e
  have ez : ‖f t - f x‖ = 0 := le_antisymm e (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ez)

theorem constantOnConnected {W : Type u} (f : ℝ → W) {s : Set ℝ}
    (hs : IsPreconnected s) (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (hl : ∀ t ∈ s,∀ᶠ z in 𝓝 t,f z = f t) : f b = f a := by
  let A := interior {t | f t = f a}
  let B := interior {t | f t ≠ f a}
  have hA (x : ℝ) (hx : x ∈ s) (he : f x = f a) : x ∈ A := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hl x hx] with t ht
    exact ht.trans he
  have hB (x : ℝ) (hx : x ∈ s) (he : f x ≠ f a) : x ∈ B := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hl x hx] with t ht
    exact fun e => he (ht.symm.trans e)
  have cover : s ⊆ A ∪ B := by
    intro x hx
    by_cases he : f x = f a
    · exact Or.inl (hA x hx he)
    · exact Or.inr (hB x hx he)
  by_contra he
  obtain ⟨z,hz⟩ := hs A B isOpen_interior isOpen_interior cover
    ⟨a,ha,hA a ha rfl⟩ ⟨b,hb,hB b hb he⟩
  have hm : z ∈ A ∧ z ∈ B := hz.2
  exact (show f z ≠ f a from interior_subset hm.2) (interior_subset hm.1)

/-- Integrate the vector field obtained by differentiating the second
argument of a local group product. -/
theorem productCurve [CompleteSpace V] (o : V) (F : V → V → V)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (o,o))
    (hi : F o =ᶠ[𝓝 o] id) (ξ : V) :
    ∃ a : ℝ → V,a 0 = o ∧ HasDerivAt a ξ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),HasDerivAt a (fderiv ℝ (F (a t)) o ξ) t := by
  have hk : ContDiffAt ℝ 1 (fun _ : V => o) o := contDiffAt_const
  have hd : ContDiffAt ℝ 1 (fun z => fderiv ℝ (F z) o) o := by
    exact hf.fderiv (g := fun _ : V => o) hk (by simp)
  have hv : ContDiffAt ℝ 1 (fun z => fderiv ℝ (F z) o ξ) o :=
    hd.clm_apply contDiffAt_const
  obtain ⟨a,ha,hda⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  simp_rw [← Real.ball_eq_Ioo,← Metric.eventually_nhds_iff_ball] at hda
  refine ⟨a,ha,?_,hda⟩
  have h0 := hda.self_of_nhds
  rw [ha,hi.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply] at h0
  exact h0

end Curves

section ProductDifferentiation

variable {A B C : ComplexManifold.{u}}

theorem freezeRight {F : A.carrier → B.carrier → C.carrier}
    (h : HolTwo A B C F) (x : A.carrier) (y : B.carrier) (c : C.carrier)
    (hc : F x y ∈ (chartAt C.model c).source) :
    (∀ᶠ z in 𝓝 (chartAt A.model x x),
      F ((chartAt A.model x).symm z) y ∈ (chartAt C.model c).source) ∧
    ContDiffAt ℂ ∞ (fun z => chartAt C.model c (F ((chartAt A.model x).symm z) y))
      (chartAt A.model x x) := by
  let e := chartAt A.model x
  let d := chartAt B.model y
  let k := chartAt C.model c
  have hy : y ∈ d.source := mem_chart_source _ _
  have hp : ContDiffAt ℂ ∞ (fun t : A.model => (t,d y)) (e x) := by fun_prop
  have hm := hp.continuousAt.eventually (h x y c hc).1
  have hd := (h x y c hc).2.comp (e x) hp
  change ∀ᶠ t in 𝓝 (e x),F (e.symm t) (d.symm (d y)) ∈ k.source at hm
  change ContDiffAt ℂ ∞ (fun t => k (F (e.symm t) (d.symm (d y)))) (e x) at hd
  rw [d.left_inv hy] at hm hd
  exact ⟨hm,hd⟩

theorem freezeLeft {F : A.carrier → B.carrier → C.carrier}
    (h : HolTwo A B C F) (x : A.carrier) (y : B.carrier) (c : C.carrier)
    (hc : F x y ∈ (chartAt C.model c).source) :
    (∀ᶠ z in 𝓝 (chartAt B.model y y),
      F x ((chartAt B.model y).symm z) ∈ (chartAt C.model c).source) ∧
    ContDiffAt ℂ ∞ (fun z => chartAt C.model c (F x ((chartAt B.model y).symm z)))
      (chartAt B.model y y) := by
  let e := chartAt A.model x
  let d := chartAt B.model y
  let k := chartAt C.model c
  have hx : x ∈ e.source := mem_chart_source _ _
  have hp : ContDiffAt ℂ ∞ (fun t : B.model => (e x,t)) (d y) := by fun_prop
  have hm := hp.continuousAt.eventually (h x y c hc).1
  have hd := (h x y c hc).2.comp (d y) hp
  change ∀ᶠ t in 𝓝 (d y),F (e.symm (e x)) (d.symm t) ∈ k.source at hm
  change ContDiffAt ℂ ∞ (fun t => k (F (e.symm (e x)) (d.symm t))) (d y) at hd
  rw [e.left_inv hx] at hm hd
  exact ⟨hm,hd⟩

theorem chartChangeSmooth (M : ComplexManifold.{u}) (a b : M.carrier)
    (h : b ∈ (chartAt M.model a).source) :
    ContDiffAt ℝ ∞ (fun z => chartAt M.model b ((chartAt M.model a).symm z))
      (chartAt M.model a b) := by
  let e := chartAt M.model a
  have hc : ContMDiffAt 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) ∞ e.symm (e b) := by
    have he : ContMDiffOn 𝓘(ℝ,M.model) 𝓘(ℝ,M.model) ∞ e.symm e.target :=
      contMDiffOn_chart_symm (I := 𝓘(ℝ,M.model)) (n := ∞) (x := a)
    exact he.contMDiffAt (e.open_target.mem_nhds (e.map_source h))
  have hd := (contMDiffAt_iff.mp hc).2
  change ContDiffWithinAt ℝ ∞
    (fun z => chartAt M.model (e.symm (e b)) (e.symm z))
    (Set.range (@id M.model)) (e b) at hd
  rw [e.left_inv h,Set.range_id,contDiffWithinAt_univ] at hd
  exact hd

end ProductDifferentiation

def representation (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : G.carrier →* Equiv.Perm Y.carrier where
  toFun g := ⟨fun y => g • y,fun y => g⁻¹ • y,
    fun y => inv_smul_smul g y,fun y => smul_inv_smul g y⟩
  map_one' := Equiv.ext fun y => one_smul G.carrier y
  map_mul' g k := Equiv.ext fun y => mul_smul g k y

def effectiveGroupMap (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : G.carrier →* (representation G Y).range where
  toFun g := ⟨representation G Y g,g,rfl⟩
  map_one' := Subtype.ext (map_one (representation G Y))
  map_mul' g k := Subtype.ext (map_mul (representation G Y) g k)

theorem groupQuotient (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] :
    Function.Surjective (effectiveGroupMap G Y) ∧
    ∀ g,effectiveGroupMap G Y g = 1 ↔ ∀ y : Y.carrier,g • y = y := by
  constructor
  · intro p
    obtain ⟨g,hg⟩ := p.property
    exact ⟨g,Subtype.ext hg⟩
  · intro g
    constructor
    · intro e y
      exact congrArg (fun p : (representation G Y).range => p.val y) e
    · intro e
      apply Subtype.ext
      apply Equiv.ext
      exact e

abbrev unitChart (G : ComplexManifold.{u}) [Group G.carrier] :=
  chartAt G.model (1 : G.carrier)

abbrev unitCoord (G : ComplexManifold.{u}) [Group G.carrier] : G.model :=
  unitChart G 1

def actionAtOne (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (y : Y.carrier) (v : G.model) : Y.model :=
  chartAt Y.model y ((effectiveGroupMap G Y ((unitChart G).symm v)).val y)

def KernelVelocity (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (ξ : G.model) : Prop :=
  ∃ a : ℝ → G.model,a 0 = unitCoord G ∧ HasDerivAt a ξ 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),effectiveGroupMap G Y ((unitChart G).symm (a t)) = 1

section InfinitesimalKernel

variable {G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]

theorem tau_sign (h : HolAction G Y) (ξ : G.model) (y : Y.carrier) :
    (tau0 h ξ).val y = -(fderiv ℂ (actionAtOne G Y y) (unitCoord G) ξ) := rfl

theorem orbitSmooth (h : HolAction G Y) (y : Y.carrier) :
    ContDiffAt ℂ ∞ (actionAtOne G Y y) (unitCoord G) := by
  have hy : (1 : G.carrier) • y ∈ (chartAt Y.model y).source := by
    rw [one_smul]
    exact mem_chart_source _ _
  exact (freezeRight h 1 y y hy).2

theorem quotientOnto (h : HolAction G Y) : Function.Surjective (quotientMap h) :=
  Submodule.mkQ_surjective _

theorem quotientZero (h : HolAction G Y) (ξ : G.model) :
    quotientMap h ξ = 0 ↔ tau0 h ξ = 0 := by
  constructor
  · intro e
    rw [← tauHat0_quotient h,e,map_zero]
  · intro e
    apply tauHat0_injective h
    rw [tauHat0_quotient,e,map_zero]

theorem tangentKernel (h : HolAction G Y) (ξ : G.model) :
    quotientMap h ξ = 0 ↔ ∀ y : Y.carrier,
      fderiv ℂ (actionAtOne G Y y) (unitCoord G) ξ = 0 := by
  rw [quotientZero]
  constructor
  · intro e y
    have hz : (tau0 h ξ).val y = 0 := congrArg (fun w : H0 Y => w.val y) e
    rwa [tau_sign,neg_eq_zero] at hz
  · intro e
    apply Subtype.ext
    funext y
    change (tau0 h ξ).val y = 0
    rw [tau_sign,e,neg_zero]

/-- Evaluate a moving group element in a fixed output chart. -/
theorem orbitInChart (h : HolAction G Y) (z : G.model)
    (hz : z ∈ (unitChart G).target) (y c : Y.carrier)
    (hc : (unitChart G).symm z • y ∈ (chartAt Y.model c).source) :
    (∀ᶠ t in 𝓝 z,(unitChart G).symm t • y ∈ (chartAt Y.model c).source) ∧
    ContDiffAt ℝ ∞ (fun t => chartAt Y.model c ((unitChart G).symm t • y)) z := by
  let e := unitChart G
  let g := e.symm z
  let d := chartAt G.model g
  let k := chartAt Y.model c
  have ht : ContDiffAt ℝ ∞ (fun t => d (e.symm t)) z := by
    have t := chartChangeSmooth G 1 (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at t
    exact t
  have hm : ∀ᶠ t in 𝓝 z,e.symm t ∈ d.source :=
    (e.symm.continuousAt hz).eventually (d.open_source.mem_nhds (mem_chart_source _ _))
  have hf := freezeRight h g y c hc
  constructor
  · have hu := ht.continuousAt.eventually hf.1
    filter_upwards [hm,hu] with t htd hu'
    change d.symm (d (e.symm t)) • y ∈ k.source at hu'
    rwa [d.left_inv htd] at hu'
  · apply ((hf.2.restrict_scalars ℝ).comp z ht).congr_of_eventuallyEq
    filter_upwards [hm] with t htd
    change k (e.symm t • y) = k (d.symm (d (e.symm t)) • y)
    rw [d.left_inv htd]

/-- The product rule for the orbit of a left invariant vector. -/
theorem orbitKilled (hg : ComplexGroup G) (h : HolAction G Y)
    (ξ : G.model) (hξ : quotientMap h ξ = 0) (z : G.model)
    (hz : z ∈ (unitChart G).target) (y c : Y.carrier)
    (hc : (unitChart G).symm z • y ∈ (chartAt Y.model c).source) :
    fderiv ℝ (fun t => chartAt Y.model c ((unitChart G).symm t • y)) z
      (fderiv ℝ (fun w => unitChart G ((unitChart G).symm z * (unitChart G).symm w))
        (unitCoord G) ξ) = 0 := by
  let e := unitChart G
  let o := unitCoord G
  let d := chartAt Y.model y
  let k := chartAt Y.model c
  let g := e.symm z
  let R : G.model → G.model := fun w => e (g * e.symm w)
  let A : G.model → Y.model := fun t => k (e.symm t • y)
  let B : Y.model → Y.model := fun w => k (g • d.symm w)
  let U := actionAtOne G Y y
  have h1 : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have hy : y ∈ d.source := mem_chart_source _ _
  have hg1 : g * 1 ∈ e.source := by
    rw [mul_one]
    exact e.map_target hz
  have h1y : (1 : G.carrier) • y ∈ d.source := by
    rw [one_smul]
    exact hy
  have hm := freezeLeft hg.1 g 1 1 hg1
  have hu := freezeRight h 1 y y h1y
  have hb := freezeLeft h g y c hc
  have r0 : R o = z := by
    change e (e.symm z * e.symm (e 1)) = z
    rw [e.left_inv h1,mul_one,e.right_inv hz]
  have u0 : U o = d y := by
    change d (e.symm (e 1) • y) = d y
    rw [e.left_inv h1,one_smul]
  have da : HasFDerivAt A (fderiv ℝ A z) (R o) := by
    rw [r0]
    exact ((orbitInChart h z hz y c hc).2.differentiableAt (by simp)).hasFDerivAt
  have dr : HasFDerivAt R (fderiv ℝ R o) o :=
    ((hm.2.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have db : HasFDerivAt B (fderiv ℝ B (d y)) (U o) := by
    rw [u0]
    exact ((hb.2.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have du : HasFDerivAt U ((fderiv ℂ U o).restrictScalars ℝ) o :=
    ((orbitSmooth h y).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have eq : A ∘ R =ᶠ[𝓝 o] B ∘ U := by
    filter_upwards [hm.1,hu.1] with w hw hw'
    change k (e.symm (e (g * e.symm w)) • y) = k (g • d.symm (d (e.symm w • y)))
    rw [e.left_inv hw,d.left_inv hw',mul_smul]
  have he := (da.comp o dr).unique ((db.comp o du).congr_of_eventuallyEq eq)
  have ht : fderiv ℝ A z (fderiv ℝ R o ξ) = fderiv ℝ B (d y) (fderiv ℂ U o ξ) :=
    DFunLike.congr_fun he ξ
  rw [show fderiv ℂ U o ξ = 0 from (tangentKernel h ξ).mp hξ y,map_zero] at ht
  exact ht

/-- One integral curve works for every point of Y. The interval is
chosen using the group chart independently of the fiber point. -/
theorem kernelCurve (hg : ComplexGroup G) (h : HolAction G Y)
    (ξ : G.model) (hξ : quotientMap h ξ = 0) : KernelVelocity G Y ξ := by
  let e := unitChart G
  let o := unitCoord G
  let F : G.model → G.model → G.model := fun z w => e (e.symm z * e.symm w)
  have h1 : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have h11 : (1 : G.carrier) * 1 ∈ e.source := by
    rw [one_mul]
    exact h1
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) (o,o) :=
    (hg.1 1 1 1 h11).2.restrict_scalars ℝ
  have hi : F o =ᶠ[𝓝 o] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source h1)] with z hz
    change e (e.symm (e 1) * e.symm z) = z
    rw [e.left_inv h1,one_mul,e.right_inv hz]
  let : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  obtain ⟨a,ha,da,hda⟩ := productCurve o F hf hi ξ
  have ha0 : a 0 ∈ e.target := by
    rw [ha]
    exact e.map_source h1
  have hat : ∀ᶠ t in 𝓝 (0 : ℝ),a t ∈ e.target :=
    da.continuousAt.eventually (e.open_target.mem_nhds ha0)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp (hda.and hat)
  refine ⟨a,ha,da,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  apply ((groupQuotient G Y).2 _).mpr
  intro y
  let f : ℝ → Y.carrier := fun x => e.symm (a x) • y
  have hl : ∀ x ∈ Metric.ball (0 : ℝ) r,∀ᶠ u in 𝓝 x,f u = f x := by
    intro x hx
    let k := chartAt Y.model (f x)
    have hfx : f x ∈ k.source := mem_chart_source _ _
    have hm : ∀ᶠ u in 𝓝 x,f u ∈ k.source :=
      (hs x hx).1.continuousAt.eventually (orbitInChart h (a x) (hs x hx).2 y (f x) hfx).1
    have hd : ∀ᶠ u in 𝓝 x,HasDerivAt (fun z => k (f z)) 0 u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx,hm] with u hu hfu
      have hu' := hs u hu
      have hd' := ((orbitInChart h (a u) hu'.2 y (f x) hfu).2.differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt u hu'.1
      have he := orbitKilled hg h ξ hξ (a u) hu'.2 y (f x) hfu
      change HasDerivAt (fun z => k (f z))
        (fderiv ℝ (fun z => k (e.symm z • y)) (a u)
          (fderiv ℝ (F (a u)) o ξ)) u at hd'
      rw [show fderiv ℝ (fun z => k (e.symm z • y)) (a u)
        (fderiv ℝ (F (a u)) o ξ) = 0 from he] at hd'
      exact hd'
    filter_upwards [hm,locallyFlat (fun z => k (f z)) x hd] with u hu he
    exact k.injOn hu hfx he
  have he := constantOnConnected f (convex_ball (0 : ℝ) r).isPreconnected
    0 t (Metric.mem_ball_self hr) ht hl
  change f t = y
  rw [he]
  change e.symm (a 0) • y = y
  rw [ha,e.left_inv h1,one_smul]

/-- Identification of the Lie algebra of the action kernel. -/
theorem kernelVelocity_iff (hg : ComplexGroup G) (h : HolAction G Y) (ξ : G.model) :
    quotientMap h ξ = 0 ↔ KernelVelocity G Y ξ := by
  constructor
  · exact kernelCurve hg h ξ
  · rintro ⟨a,ha,da,he⟩
    apply (tangentKernel h ξ).mpr
    intro y
    let W := actionAtOne G Y y
    let o := unitCoord G
    have dw : HasFDerivAt W ((fderiv ℂ W o).restrictScalars ℝ) (a 0) := by
      rw [ha]
      exact ((orbitSmooth h y).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have eq : W ∘ a =ᶠ[𝓝 (0 : ℝ)] fun _ => chartAt Y.model y y := by
      filter_upwards [he] with t ht
      exact congrArg (chartAt Y.model y) (((groupQuotient G Y).2 _).mp ht y)
    have dc : HasDerivAt (fun _ : ℝ => chartAt Y.model y y) 0 0 := hasDerivAt_const _ _
    exact (dw.comp_hasDerivAt 0 da).unique (dc.congr_of_eventuallyEq eq)

end InfinitesimalKernel

end NzLean.DifferentialGeometry.AssociatedCharts231
end
