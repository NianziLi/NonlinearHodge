import ComplexFiberBundle.Geometry.Mabuchi.OrbitEquation
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

namespace FrameComparison

/-- Second argument of the logarithmic difference chart. -/
def delta (P : LieChart G E) (z : E × E) : E :=
  P.e ((P.e.symm z.1)⁻¹ * P.e.symm z.2)

lemma delta_smooth (P : LieChart G E) : ContDiffAt ℝ ∞ (delta P) (0,0) := by
  let invc := fun x : E => P.e (P.e.symm x)⁻¹
  let k := fun z : E × E => (invc z.1,z.2)
  have hi : ContDiffAt ℝ ∞ invc 0 := P.inversion.restrict_scalars ℝ
  have hk : ContDiffAt ℝ ∞ k (0,0) :=
    (hi.comp (f := Prod.fst) (0,0) contDiffAt_fst).prodMk contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (fun z : E × E =>
      P.e (P.e.symm z.1 * P.e.symm z.2)) (k (0,0)) := by
    simp only [k,invc,P.symm_zero,inv_one,P.centre]
    exact prod_smooth P
  have hc : ContinuousAt (fun z : E × E => (P.e.symm z.1)⁻¹) (0,0) :=
    ((P.e.symm.continuousAt P.zero_mem).comp (f := Prod.fst) (x := ((0:E),(0:E))) continuousAt_fst).inv
  have h0 : (P.e.symm (0:E))⁻¹ ∈ P.e.source := by
    rw [P.symm_zero,inv_one]
    exact P.one_mem
  apply (hm.comp (0,0) hk).congr_of_eventuallyEq
  filter_upwards [hc (P.e.open_source.mem_nhds h0)] with z hz
  simp only [Function.comp_apply,delta,k,invc,P.e.left_inv hz]

def leftRate (P : LieChart G E) (x : ℝ → E) (t : ℝ) : E :=
  fderiv ℝ (delta P) (x t,x t) (0,deriv x t)

lemma rate_at_origin (P : LieChart G E) (X : E) :
    fderiv ℝ (delta P) (0,0) (0,X) = X := by
  have h := (delta_smooth P).differentiableAt (by simp)
  have hp := pair_speed (hasDerivAt_const (0:ℝ) (0:E))
    ((hasDerivAt_id' (0:ℝ)).smul_const X)
  simp only [one_smul] at hp
  have h0 : DifferentiableAt ℝ (delta P) (0,(0:ℝ) • X) := by simpa using h
  have hh := h0.hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [Function.comp_def,delta,P.symm_zero,inv_one,one_mul,zero_smul] at hh
  exact hh.unique (P.line X).speed

def chartDrift (P : LieChart G E) (X : E) : E :=
  fderiv ℝ (fderiv ℝ (delta P)) (0,0) (X,X) (0,X)

lemma rate_jet (P : LieChart G E) {x : ℝ → E} {X : E} (hjet : Jet x)
    (hx : x 0 = 0) (hv : HasDerivAt x X 0) :
    HasDerivAt (leftRate P x)
      (chartDrift P X + deriv (deriv x) 0) 0 := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (delta P)) (x 0,x 0) := by
    rw [hx]
    exact (delta_smooth P).fderiv_right (by simp)
  have h := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (pair_speed hv hv)
  have hk := h.clm_apply (pair_speed (hasDerivAt_const (0:ℝ) (0:E)) hjet.2.hasDerivAt)
  simp only [Function.comp_apply,hx,hv.deriv,rate_at_origin] at hk
  exact hk

lemma local_rate {c : ℝ → G} {X : E} (hc : P.Curve c X)
    (hj : Jet (fun t => P.e (c t))) :
    ∀ᶠ s in 𝓝 (0:ℝ), P.Curve (fun t => (c s)⁻¹ * c (s+t))
      (leftRate P (fun t => P.e (c t)) s) := by
  let x := fun t => P.e (c t)
  have he : x 0 = 0 := (congrArg P.e hc.start).trans P.centre
  have he' : (fun t => P.e.symm (x t)) =ᶠ[𝓝 (0:ℝ)] c := hc.inverse_chart
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), x t ∈ P.e.target := by
    have h0 : x 0 ∈ P.e.target := he.symm ▸ P.zero_mem
    exact hc.speed.continuousAt (P.e.open_target.mem_nhds h0)
  have hp : Tendsto (fun t => (x t,x t)) (𝓝 0) (𝓝 (0,0)) := by
    have hxc : ContinuousAt x 0 := hc.speed.continuousAt
    simpa only [ContinuousAt,he] using hxc.prodMk hxc
  filter_upwards [hj.1,he'.eventuallyEq_nhds,hx,hp.eventually (near_diff (delta_smooth P))]
    with s hs heq hxs hd
  have hxs' : DifferentiableAt ℝ x s := hs
  have hc' : ContinuousAt c s :=
    ((P.e.symm.continuousAt hxs).comp hxs'.continuousAt).congr_of_eventuallyEq heq.symm
  have ht : HasDerivAt (fun t : ℝ => s+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add s
  refine ⟨by simp,?_,?_⟩
  · have hz : ContinuousAt c (s+0) := by simpa using hc'
    exact continuousAt_const.mul (hz.comp (f := fun t => s+t) ht.continuousAt)
  · have hv : HasDerivAt x (deriv x s) (s+0) := by simpa using hxs'.hasDerivAt
    have hst : HasDerivAt (fun t => x (s+t)) (deriv x s) 0 := by
      simpa only [Function.comp_def,one_smul] using hv.scomp 0 ht
    have hd' : DifferentiableAt ℝ (delta P) (x s,x (s+0)) := by simpa using hd
    have h := hd'.hasFDerivAt.comp_hasDerivAt 0
      (pair_speed (hasDerivAt_const (0:ℝ) (x s)) hst)
    rw [add_zero] at h
    have he0 : Tendsto (fun t => s+t) (𝓝 0) (𝓝 s) := by
      simpa only [add_zero] using ht.continuousAt.tendsto
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [he0.eventually heq] with t heqt
    simp only [Function.comp_apply,delta,heqt,heq.self_of_nhds]

private def contLin {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →ₗ[ℝ] W) : V →L[ℝ] W :=
  ⟨f,f.continuous_of_finiteDimensional⟩

private def contBil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  contLin (show V →ₗ[ℝ] V →L[ℝ] ℝ from
    { toFun := fun x => contLin (B x)
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_add B x y) z
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_smul B r x) z })

variable (R : P.RealForm K) (m : MetricTensor P K)

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

lemma moving_formula (a g c : G) (Z : E) :
    movingField R a Z (project K (g * c)) =
      dProject R (g * c) (P.ad c⁻¹ (P.ad (g⁻¹ * a) Z)) := by
  let l := a⁻¹ * (g*c)
  have he : g*c = a*l := (mul_inv_cancel_left a (g*c)).symm
  conv_lhs => rw [he,← left_project,movingField_left,fundamental_project,dLeft_project,← he]
  rw [← P.ad_mul,show l⁻¹ = c⁻¹ * (g⁻¹ * a) by dsimp only [l]; group]

lemma moving_pull (hi : IsInvariant R m) (a g c : G) (Z X : E) :
    m (project K (g*c)) (dProject R (g*c) X)
      (movingField R a Z (project K (g*c))) =
    m (project K 1) (dProject R 1 X) (pulled R (P.ad (g⁻¹*a) Z) c) := by
  rw [moving_formula]
  have h := hi (g*c) (project K 1) (dProject R 1 X)
    (dProject R 1 (P.ad c⁻¹ (P.ad (g⁻¹*a) Z)))
  simpa only [pulled,left_project,dLeft_project,mul_one] using h

def velocityOf (g : G) (c : ℝ → G) (t : ℝ) : P.lie K :=
  dProject R (g*c t) (leftRate P (fun u => P.e (c u)) t)

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma velocity_actual {p : ℝ → G ⧸ K} {g : G} {c : ℝ → G} {X : E}
    (hc : P.Curve c X) (hj : Jet (fun t => P.e (c t)))
    (he : p =ᶠ[𝓝 0] fun t => project K (g*c t)) :
    ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (velocityOf R g c s) := by
  filter_upwards [local_rate hc hj, he.eventuallyEq_nhds] with s hs hh
  have ht : Tendsto (fun t => s+t) (𝓝 0) (𝓝 s) := by
    simpa only [ContinuousAt,add_zero] using
      (show ContinuousAt (fun t => s+t) 0 from continuousAt_const.add continuousAt_id)
  refine ⟨g*c s, fun t => g*c (s+t), leftRate P (fun u => P.e (c u)) s,
    ?_, ht.eventually hh, rfl⟩
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hs

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma velocityAtZero (g : G) {c : ℝ → G} {X : E} (hc : P.Curve c X) :
    velocityOf R g c 0 = dProject R g X := by
  simp only [velocityOf,leftRate,hc.speed.deriv,hc.start,mul_one,P.centre,rate_at_origin]

def metricTest (p : ℝ → G ⧸ K) (V : ℝ → P.lie K) (a : G) (Z : E) (t : ℝ) : ℝ :=
  m (p t) (V t) (movingField R a Z (p t))

def rateCorrection (g a : G) (X Z : E) : ℝ :=
  m (project K 1) (dProject R 1 (chartDrift P X)) (dProject R 1 (P.ad (g⁻¹*a) Z)) +
  m (project K 1) (dProject R 1 X) (bracketAtOrigin R X (P.ad (g⁻¹*a) Z))

lemma metricTest_deriv (hi : IsInvariant R m) {p : ℝ → G ⧸ K} {g : G}
    {c : ℝ → G} {X : E} (hc : P.Curve c X) (hj : Jet (fun t => P.e (c t)))
    (he : p =ᶠ[𝓝 0] fun t => project K (g*c t)) (a : G) (Z : E) :
    HasDerivAt (metricTest R m p (velocityOf R g c) a Z)
      (m (project K 1) (dProject R 1 (deriv (deriv (fun t => P.e (c t))) 0))
        (dProject R 1 (P.ad (g⁻¹*a) Z)) + rateCorrection R m g a X Z) 0 := by
  let B := contBil (m (project K 1))
  let D := contLin (dProject R 1)
  let x := fun t => P.e (c t)
  let W := P.ad (g⁻¹*a) Z
  have hx := (congrArg P.e hc.start).trans P.centre
  have hx0 : leftRate P x 0 = X := by
    have hd : deriv x 0 = X := hc.speed.deriv
    have h0 : x 0 = 0 := hx
    rw [leftRate,h0,hd,rate_at_origin]
  have hD : HasDerivAt (fun t => D (leftRate P x t))
      (D (chartDrift P X + deriv (deriv x) 0)) 0 :=
    D.hasFDerivAt.comp_hasDerivAt 0 (rate_jet P hj hx hc.speed)
  have hB : HasDerivAt (fun t => B (D (leftRate P x t)))
      (B (D (chartDrift P X + deriv (deriv x) 0))) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 hD
  have hp := hB.clm_apply (pulled_speed R hc W)
  rw [hx0,hc.start,pulled_one] at hp
  have heq : B (D (chartDrift P X + deriv (deriv x) 0)) (dProject R 1 W) +
      B (D X) (bracketAtOrigin R X W) =
      m (project K 1) (dProject R 1 (deriv (deriv x) 0)) (dProject R 1 W) +
        rateCorrection R m g a X Z := by
    rw [map_add,map_add,add_apply,add_comm (B _ _),add_assoc]
    rfl
  rw [heq] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [metricTest,ht]
  exact moving_pull R m hi a g (c t) Z _

/-- Matched first jets cancel both the coordinate drift and the variation
of the test field. This comparison holds in every moving frame. -/
lemma transport_rate (hi : IsInvariant R m) {p q : ℝ → G ⧸ K} {g : G}
    {c e : ℝ → G} {X : E} (hc : P.Curve c X) (hj : Jet (fun t => P.e (c t)))
    (hpc : p =ᶠ[𝓝 0] fun t => project K (g*c t))
    (he : P.Curve e X) (hk : Jet (fun t => P.e (e t)))
    (hqe : q =ᶠ[𝓝 0] fun t => project K (g*e t))
    (a : G) (Z : E) :
    let b := dProject R g (deriv (deriv (fun t => P.e (c t))) 0 -
      deriv (deriv (fun t => P.e (e t))) 0)
    HasDerivAt (fun t => metricTest R m p (velocityOf R g c) a Z t -
      metricTest R m q (velocityOf R g e) a Z t)
      (m (p 0) b (movingField R a Z (p 0))) 0 := by
  let r := deriv (deriv (fun t => P.e (c t))) 0
  let s := deriv (deriv (fun t => P.e (e t))) 0
  have h := (metricTest_deriv R m hi hc hj hpc a Z).sub
    (metricTest_deriv R m hi he hk hqe a Z)
  have hw := moving_pull R m hi a g 1 Z (r-s)
  rw [mul_one,pulled_one,map_sub (dProject R 1),map_sub (m _),LinearMap.sub_apply] at hw
  have hp : p 0 = project K g := by
    simpa only [hc.start,mul_one] using hpc.self_of_nhds
  dsimp only
  rw [hp,hw]
  rw [add_sub_add_right_eq_sub] at h
  exact h

lemma transfer_frame (hi : IsInvariant R m) {p q : ℝ → G ⧸ K} {g : G}
    {c e : ℝ → G} {X : E} (hc : P.Curve c X) (hj : Jet (fun t => P.e (c t)))
    (hpc : p =ᶠ[𝓝 0] fun t => project K (g*c t))
    (he : P.Curve e X) (hk : Jet (fun t => P.e (e t)))
    (hqe : q =ᶠ[𝓝 0] fun t => project K (g*e t))
    {V W : ℝ → P.lie K} (hV : V =ᶠ[𝓝 0] velocityOf R g c)
    (hW : W =ᶠ[𝓝 0] velocityOf R g e)
    {a : G} {U : E} (hframe : FrameAcceleration R m q W 0 a U 0) :
    FrameAcceleration R m p V 0 a U
      (dProject R g (deriv (deriv (fun t => P.e (c t))) 0 -
        deriv (deriv (fun t => P.e (e t))) 0)) := by
  have hp : p 0 = q 0 := by
    simpa only [hc.start,he.start] using (hpc.self_of_nhds.trans (show (fun t => project K (g*c t)) 0 = (fun t => project K (g*e t)) 0 by simp [hc.start,he.start])).trans hqe.self_of_nhds.symm
  have hv : V 0 = W 0 := by
    rw [hV.self_of_nhds,hW.self_of_nhds,velocityAtZero R g hc,velocityAtZero R g he]
  refine ⟨hp.trans hframe.1,hv.trans hframe.2.1,?_⟩
  intro Z
  obtain ⟨r,hr,hd,ht⟩ := hframe.2.2 Z
  refine ⟨r,hr,hd,?_⟩
  have hz (v : P.lie K) : m (q 0) 0 v = 0 := by simp
  rw [hz,zero_add] at ht
  have h0 := transport_rate R m hi hc hj hpc he hk hqe a Z
  have hh := h0.add ht
  rw [← hp,← hv] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hV,hW] with t ht₁ ht₂
  simp only [Pi.add_apply,zero_add,metricTest,ht₁,ht₂,sub_add_cancel]

lemma frame_unique (hpos : ∀ q v, v ≠ 0 → 0 < m q v v)
    {p : ℝ → G ⧸ K} {V : ℝ → P.lie K} {a : G} {U : E} {b b' : P.lie K}
    (h : FrameAcceleration R m p V 0 a U b)
    (h' : FrameAcceleration R m p V 0 a U b') : b = b' := by
  obtain ⟨Z, hZ⟩ := dProject_surjective R a (b-b')
  have hf : movingField R a Z (p 0) = b-b' := by
    rw [h.1, movingField_project, hZ]
  obtain ⟨r, _, hr, hbr⟩ := h.2.2 Z
  obtain ⟨t, _, ht, hbt⟩ := h'.2.2 Z
  rw [hr.unique ht] at hbr
  have he := add_right_cancel (hbr.unique hbt)
  rw [hf] at he
  by_contra hn
  apply ne_of_gt (hpos (p 0) (b-b') (sub_ne_zero.mpr hn))
  rw [map_sub (m (p 0)),LinearMap.sub_apply,he,sub_self]

end FrameComparison
open FrameComparison

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma velocity_unique (I : Induced A Ω R) {p : ℝ → G ⧸ A.stabilizer Ω}
    {v w : P.lie (A.stabilizer Ω)} (hv : QuotientVelocity R p v)
    (hw : QuotientVelocity R p w) : v = w := by
  apply I.injective (p 0)
  apply normalizedPotential_unique (I.inClass (p 0)).2.1 _ _
    (I.normalized _ _).1 (I.normalized _ _).1 (I.normalized _ _).2 (I.normalized _ _).2
  intro c z hz a b
  exact (I.differential hv c z hz a b).unique (I.differential hw c z hz a b)

/-- In a neighborhood of zero the lifted-curve velocity exists, and
the intrinsic second-jet equation at zero agrees with the
Levi-Civita equation in the moving frame of a reference geodesic.
One frame works for all velocities representing this same germ,
all possible accelerations, and all test directions. -/
theorem frame_acceleration_iff (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0) :
    (∃ V : ℝ → P.lie (A.stabilizer Ω),
       ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s)) ∧
    ∃ (a : G) (U : E), ∀ V : ℝ → P.lie (A.stabilizer Ω),
      (∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s)) →
      ∀ b, FrameAcceleration R I.m p V 0 a U b ↔ OrbitAcceleration R I.m p b := by
  let H := A.stabilizer Ω
  obtain ⟨L⟩ := exponential_nonempty P
  obtain ⟨s,hs,he⟩ := hp
  let g := s 0
  let c := fun t => g⁻¹ * s t
  let x := fun t => P.e (c t)
  let X := deriv x 0
  have hc : P.Curve c X :=
    ⟨inv_mul_cancel _,continuousAt_const.mul hs.1,
      (hs.2.differentiableAt (by simp)).hasDerivAt⟩
  have hj : Jet x := smooth_jet hs.2
  have hpc : p =ᶠ[𝓝 0] fun t => project H (g*c t) := by
    simpa only [c,mul_inv_cancel_left] using he
  have hv := velocity_actual R hc hj hpc
  refine ⟨⟨velocityOf R g c,hv⟩,?_⟩
  obtain ⟨ξ,hξ⟩ := (axis_bijective R g).2 (dProject R g X)
  let T := P.axisMap H ξ
  let D := X-T
  have hd : D ∈ P.lie H := by
    rw [← dProject_zero R g]
    exact (map_sub (dProject R g) X T).trans (sub_eq_zero.mpr hξ.symm)
  have hD := (A.exp_iff h L D).mp (A.dF_lie h hd)
  let e := fun t : ℝ => L.exp (t • T) * L.exp (t • D)
  let y := fun t => P.e (e t)
  let q := cartanPath H L g T
  have he' : P.Curve e X := by
    have hh := (L.tangent T).mul (L.tangent D)
    rwa [show T + D = X by dsimp only [D];abel] at hh
  have hk : Jet y := multiply_exp_jet L T D
  have hqe : q =ᶠ[𝓝 0] fun t => project H (g*e t) := by
    apply Eventually.of_forall
    intro t
    apply (project_eq _ _ _).mpr
    dsimp only [q,cartanPath,e]
    rw [← mul_assoc g,inv_mul_cancel_left]
    exact hD t
  have hw := velocity_actual R he' hk hqe
  have hg : IsAffineGeodesic R I.m q := I.geodesic L g ξ
  obtain ⟨W,hW,hf⟩ := hg
  obtain ⟨a,U,hU⟩ := hf 0
  have hw' : W =ᶠ[𝓝 0] velocityOf R g e := by
    filter_upwards [hw] with t ht
    exact velocity_unique I (hW t) ht
  let Z := deriv (deriv x) 0 - deriv (deriv y) 0
  let b₀ := dProject R g Z
  have h0 : p 0 = project H g := by
    simpa only [hc.start,mul_one] using hpc.self_of_nhds
  have hb₀ : OrbitAcceleration R I.m p b₀ := by
    have hb := path_initial R L g Z
    refine ⟨L,g,ξ,cartanPath H L g Z,I.geodesic L g ξ,
      (path_initial R L g T).1.trans h0.symm,?_,hb.1.trans h0.symm,hb.2,?_⟩
    · exact ⟨g,s,X,hc,he,hξ.symm⟩
    intro f hf'
    let F := fun z => f (project H (g*z))
    let Φ := fun z => F (P.e.symm z)
    have hpx : f ∘ p =ᶠ[𝓝 0] Φ ∘ x := by
      filter_upwards [hpc,hc.inverse_chart] with t ht ht'
      simp only [Function.comp_apply,Φ,F,x,ht,ht']
    have hpy : f ∘ q =ᶠ[𝓝 0] Φ ∘ y := by
      filter_upwards [hqe,he'.inverse_chart] with t ht ht'
      simp only [Function.comp_apply,Φ,F,y,ht,ht']
    have hchain : HasDerivAt (f ∘ cartanPath H L g Z) (fderiv ℝ Φ 0 Z) 0 :=
      (L.tangent Z).chain F ((hf' g).differentiableAt (by simp))
    change deriv (deriv (f ∘ p)) 0 - deriv (deriv (f ∘ q)) 0 =
      deriv (f ∘ cartanPath H L g Z) 0
    rw [hpx.deriv.deriv_eq,hpy.deriv.deriv_eq,hchain.deriv]
    exact second_difference hj hk (hf' g)
      ((congrArg P.e hc.start).trans P.centre) ((congrArg P.e he'.start).trans P.centre)
      (hc.speed.deriv.trans he'.speed.deriv.symm)
  refine ⟨a,U,?_⟩
  intro V hV b
  have hv' : V =ᶠ[𝓝 0] velocityOf R g c := by
    filter_upwards [hv,hV] with t ht ht'
    exact velocity_unique I ht' ht
  have hb : FrameAcceleration R I.m p V 0 a U b₀ :=
    transfer_frame R I.m I.invariant hc hj hpc he' hk hqe hv' hw' ((hU 0).mpr rfl)
  exact ⟨fun ht => (frame_unique R I.m I.positive hb ht) ▸ hb₀,
    fun ht => (orbit_unique h M I hb₀ ht) ▸ hb⟩
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

namespace FrameComparison

variable (R : P.RealForm K) (m : MetricTensor P K)
variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

lemma bracket_self (X : E) : bracketAtOrigin R X X = 0 := by
  obtain ⟨L⟩ := exponential_nonempty P
  apply (pulled_speed R (L.tangent X) X).unique
  apply (hasDerivAt_const (0:ℝ) (dProject R 1 X)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  have he (t : ℝ) :
      (L.exp (s • X))⁻¹ * L.exp (t • X) * L.exp (s • X) = L.exp (t • X) := by
    rw [mul_assoc, ← L.add_time X t s, add_comm t s, L.add_time X s t,
      inv_mul_cancel_left]
  have hc : P.Curve (fun t : ℝ => L.exp (t • X)) (P.ad (L.exp (s • X))⁻¹ X) := by
    simpa only [inv_inv, he] using (L.tangent X).conj (L.exp (s • X))⁻¹
  exact congrArg (dProject R 1) (hc.speed.unique (L.tangent X).speed)

lemma skew (X Z : E) : bracketAtOrigin R Z X = -bracketAtOrigin R X Z := by
  have ha (T : E) : bracketAtOrigin R T (X+Z) =
      bracketAtOrigin R T X + bracketAtOrigin R T Z := by
    apply (pulled_speed R (P.line T) (X+Z)).unique
    simpa only [Pi.add_def,pulled,map_add] using
      (pulled_speed R (P.line T) X).add (pulled_speed R (P.line T) Z)
  have hb (T : E) : bracketAtOrigin R (X+Z) T =
      bracketAtOrigin R X T + bracketAtOrigin R Z T := by
    simp only [bracketAtOrigin,map_add]
  have h := bracket_self R (X+Z)
  rw [hb,ha,ha,bracket_self,bracket_self,zero_add,add_zero,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

lemma metric_rate (hi : IsInvariant R m) (a : G) (X Z : E) :
    HasDerivAt (fun t : ℝ =>
      let q := left a (project K (P.e.symm (t • Z)))
      m q (movingField R a X q) (movingField R a X q))
        (pairingRate R m X X Z) 0 := by
  have hd : HasDerivAt (fun u : ℝ =>
      pairing R m X X (project K (P.e.symm (u • Z))))
      (pairingRate R m X X Z) 0 :=
    (P.line Z).chain (fun b => pairing R m X X (project K b))
      (pairing_diff R m hi X X)
  refine hd.congr_of_eventuallyEq ?_
  apply Eventually.of_forall
  intro u
  simp only [movingField_left]
  exact hi a (project K (P.e.symm (u • Z))) _ _

lemma correction_zero (hi : IsInvariant R m) (hs : ∀ q u v, m q u v = m q v u)
    (a : G) (X Z : E) :
    pairingRate R m X X Z / 2 + m (project K a) (dProject R a X)
      (dLeft R a (project K 1) (bracketAtOrigin R X Z)) = 0 := by
  have hb : m (project K a) (dProject R a X)
      (dLeft R a (project K 1) (bracketAtOrigin R X Z)) =
      m (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z) := by
    simpa only [left_project, mul_one, fundamental_one, dLeft_project] using
      hi a (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z)
  rw [hb, killingEquation R m hi, hs _ (bracketAtOrigin R Z X),skew R X Z,map_neg]
  ring

lemma moving_fundamental (a : G) (Z : E) (q : G ⧸ K) :
    movingField R a Z q = fundamental R (P.ad a Z) q := by
  have h := moving_formula R a 1 (rep q) Z
  rw [one_mul,project_rep, inv_one,one_mul] at h
  exact h

/-- A coordinate-free test for acceleration by differentiating the momenta
of all infinitesimal isometries. -/
def Momentum (p : ℝ → G ⧸ K) (V : ℝ → P.lie K) (b : P.lie K) : Prop :=
  ∀ Z : E, HasDerivAt (fun t => m (p t) (V t) (fundamental R Z (p t)))
    (m (p 0) b (fundamental R Z (p 0))) 0

lemma frame_momentum_iff (hi : IsInvariant R m) (hs : ∀ q u v, m q u v = m q v u)
    {p : ℝ → G ⧸ K} {V : ℝ → P.lie K} {a : G} {X : E} {b : P.lie K}
    (hp : p 0 = project K a) (hv : V 0 = dProject R a X) :
    FrameAcceleration R m p V 0 a X b ↔ Momentum R m p V b := by
  have corr (Z : E) : pairingRate R m X X Z / 2 + m (p 0) (V 0)
      (dLeft R a (project K 1) (bracketAtOrigin R X Z)) = 0 := by
    rw [hp,hv]
    exact correction_zero R m hi hs a X Z
  constructor
  · intro h Z
    obtain ⟨r,_,hr,ht⟩ := h.2.2 (P.ad a⁻¹ Z)
    rw [hr.unique (metric_rate R m hi a X _),corr,add_zero] at ht
    simpa only [zero_add,moving_fundamental,← P.ad_mul,mul_inv_cancel,P.ad_one] using ht
  · intro h
    refine ⟨hp,hv,?_⟩
    intro Z
    refine ⟨_,frame_bracket R a X Z,metric_rate R m hi a X Z,?_⟩
    rw [corr,add_zero]
    simpa only [zero_add,moving_fundamental] using h (P.ad a Z)

end FrameComparison

open FrameComparison

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

/-- The acceleration is characterized by the Killing momenta along the
curve. In particular it is independent of all choices of translated
frames and infinitesimal generators in the Koszul formula. -/
theorem momentum_acceleration_iff (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0)
    {V : ℝ → P.lie (A.stabilizer Ω)}
    (hV : ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s))
    (b : P.lie (A.stabilizer Ω)) :
    Momentum R I.m p V b ↔ OrbitAcceleration R I.m p b := by
  obtain ⟨a,X,hX⟩ := (frame_acceleration_iff h M I hp).2
  obtain ⟨c,hc⟩ := existence h I hp
  have hf := (hX V hV c).mpr hc
  exact (frame_momentum_iff R I.m I.invariant I.symmetric hf.1 hf.2.1).symm.trans (hX V hV b)

theorem all_frames_iff (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0)
    {V : ℝ → P.lie (A.stabilizer Ω)}
    (hV : ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s))
    (b : P.lie (A.stabilizer Ω)) :
    (∃ (a : G) (X : E), FrameAcceleration R I.m p V 0 a X b) ↔
      OrbitAcceleration R I.m p b := by
  constructor
  · rintro ⟨a,X,hf⟩
    exact (momentum_acceleration_iff h M I hp hV b).mp
      ((frame_momentum_iff R I.m I.invariant I.symmetric hf.1 hf.2.1).mp hf)
  · intro hb
    obtain ⟨a,X,hX⟩ := (frame_acceleration_iff h M I hp).2
    exact ⟨a,X,(hX V hV b).mpr hb⟩

theorem any_frame_iff (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0)
    {V : ℝ → P.lie (A.stabilizer Ω)}
    (hV : ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s))
    {a : G} {X : E} (ha : p 0 = project (A.stabilizer Ω) a)
    (hx : V 0 = dProject R a X) (b : P.lie (A.stabilizer Ω)) :
    FrameAcceleration R I.m p V 0 a X b ↔ OrbitAcceleration R I.m p b :=
  (frame_momentum_iff R I.m I.invariant I.symmetric ha hx).trans
    (momentum_acceleration_iff h M I hp hV b)

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
