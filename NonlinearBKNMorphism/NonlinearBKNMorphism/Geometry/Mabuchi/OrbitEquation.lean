import NonlinearBKNMorphism.Analysis.HarmonicMaps.DeckCharts
import NonlinearBKNMorphism.Geometry.Mabuchi.HamiltonianImaginaryFlowGeodesic
import Mathlib.Tactic.Linarith

/-!
Li–Sheng, Proposition 5.27. Use the local Euler–Lagrange equations
of the paragraph preceding that proposition. Compute each term of the
trace by applying the map to a normal-coordinate line. The acceleration
is the difference of the resulting second jet and the geodesic second
jet at the same velocity. All quotient tests are taken on smooth lifts.
The ambient version uses the actual Kähler coefficients and centered
potentials. In the real ddc convention the velocity potential is half
the potential of the differential of the orbit map.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000


section Jet
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def Jet (x : ℝ → U) : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ x t) ∧ DifferentiableAt ℝ (deriv x) 0

lemma near_diff {g : U → V} {a : U} (h : ContDiffAt ℝ ∞ g a) :
    ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g t := by
  have h1 : ContDiffAt ℝ 1 g a := h.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun _ hs => hs.differentiableAt_one

lemma smooth_jet {x : ℝ → U} (h : ContDiffAt ℝ ∞ x 0) : Jet x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ x) 0 := h.fderiv_right (by simp)
  exact ⟨near_diff h, (hd.differentiableAt (by simp)).clm_apply
    (differentiableAt_const (1 : ℝ))⟩

lemma Jet.congr {x y : ℝ → U} (h : Jet x) (he : y =ᶠ[𝓝 0] x) : Jet y := by
  refine ⟨?_, h.2.congr_of_eventuallyEq he.deriv⟩
  filter_upwards [h.1, he.eventuallyEq_nhds] with s hd hs
  exact hd.congr_of_eventuallyEq hs

lemma Jet.pair {x : ℝ → U} {y : ℝ → V} (hx : Jet x) (hy : Jet y) :
    Jet (fun t => (x t,y t)) := by
  constructor
  · filter_upwards [hx.1,hy.1] with t ht ht'
    exact ht.prodMk ht'
  · apply (hx.2.prodMk hy.2).congr_of_eventuallyEq
    filter_upwards [hx.1,hy.1] with t ht ht'
    have h : HasFDerivAt (fun s => (x s,y s))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv x t)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv y t))) t :=
      ht.hasDerivAt.prodMk ht'.hasDerivAt
    have hd := h.hasDerivAt
    change HasDerivAt (fun s => (x s,y s))
      ((1:ℝ) • deriv x t,(1:ℝ) • deriv y t) t at hd
    rw [one_smul,one_smul] at hd
    exact hd.deriv

lemma Jet.chain {x : ℝ → U} {g : U → V}
    (hx : Jet x) (hg : ContDiffAt ℝ ∞ g (x 0)) :
    HasDerivAt (deriv (g ∘ x))
      ((fderiv ℝ (fderiv ℝ g) (x 0) (deriv x 0)) (deriv x 0) +
        fderiv ℝ g (x 0) (deriv (deriv x) 0)) 0 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) (x 0) := hg.fderiv_right (by simp)
  have dx := hx.1.self_of_nhds
  have hc := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dx.hasDerivAt
  refine (hc.clm_apply hx.2.hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hx.1,dx.continuousAt.eventually (near_diff hg)] with s hs hs'
  exact (hs'.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv

lemma Jet.comp {x : ℝ → U} {g : U → V}
    (hx : Jet x) (hg : ContDiffAt ℝ ∞ g (x 0)) : Jet (g ∘ x) := by
  refine ⟨?_,(hx.chain hg).differentiableAt⟩
  filter_upwards [hx.1,hx.1.self_of_nhds.continuousAt.eventually (near_diff hg)] with s hs hs'
  exact hs'.comp s hs

lemma second_difference {x y : ℝ → U} {g : U → ℝ}
    (hx : Jet x) (hy : Jet y) (hg : ContDiffAt ℝ ∞ g 0)
    (xe : x 0 = 0) (ye : y 0 = 0) (hv : deriv x 0 = deriv y 0) :
    deriv (deriv (g ∘ x)) 0 - deriv (deriv (g ∘ y)) 0 =
      fderiv ℝ g 0 (deriv (deriv x) 0 - deriv (deriv y) 0) := by
  rw [(hx.chain (g := g) (xe.symm ▸ hg : ContDiffAt ℝ ∞ g (x 0))).deriv,
      (hy.chain (g := g) (ye.symm ▸ hg : ContDiffAt ℝ ∞ g (y 0))).deriv,
      xe,ye,hv,map_sub,add_sub_add_left_eq_sub]
end Jet

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

omit [IsTopologicalGroup G] in
lemma prod_smooth (P : LieChart G E) :
    ContDiffAt ℝ ∞ (fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)) (0,0) :=
  P.product.restrict_scalars ℝ

lemma exp_jet (L : P.Exponential) (X : E) :
    Jet (fun t : ℝ => P.e (L.exp (t • X))) := by
  let x := fun t : ℝ => P.e (L.exp (t • X))
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  let D := fun t : ℝ => fderiv ℝ m (x t,0) (0,X)
  have h0 : x 0 = 0 := ((congrArg P.e (L.tangent X).start).trans P.centre)
  have hx : HasDerivAt x X 0 := (L.tangent X).speed
  have hm : ContDiffAt ℝ ∞ m (0,0) := prod_smooth P
  have hp : DifferentiableAt ℝ (fun t => (x t,(0:E))) 0 :=
    hx.differentiableAt.prodMk (differentiableAt_const _)
  have hj : ContDiffAt ℝ ∞ (fderiv ℝ m) (x 0,0) := by
    rw [h0]
    exact hm.fderiv_right (by simp)
  have hD : DifferentiableAt ℝ D 0 :=
    ((hj.differentiableAt (by simp)).comp (f := fun t => (x t,(0:E))) (0:ℝ) hp).clm_apply (differentiableAt_const _)
  have ht : Tendsto (fun t => (x t,(0:E))) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [ContinuousAt,h0] using hp.continuousAt
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt x (D s) s := by
    filter_upwards [ht.eventually (near_diff hm), (L.tangent X).inverse_chart] with s hs hi
    have hs' : DifferentiableAt ℝ m (x s,x 0) := by rw [h0];exact hs
    have hd : HasDerivAt (fun t => x (s+t)) (D s) 0 := by
      have hd' := hs'.hasFDerivAt.comp_hasDerivAt 0 (pair_speed (hasDerivAt_const (0:ℝ) (x s)) hx)
      rw [h0] at hd'
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [(L.tangent X).inverse_chart] with t hi'
      simp only [m,Function.comp_apply,x,L.add_time,hi,hi']
    have hds : HasDerivAt (fun t => x (s+t)) (D s) (s-s) := by rw [sub_self];exact hd
    let τ : ℝ → ℝ := fun t => t-s
    have hiτ : HasDerivAt τ 1 s := (hasDerivAt_id' s).sub_const s
    have heτ : HasDerivAt (fun t => x (s+t)) (D s) (τ s) := hds
    have heq (r : ℝ) : s + (r-s) = r := by abel
    simpa only [Function.comp_def,τ,heq,one_smul] using heτ.scomp s hiτ
  exact ⟨hd.mono fun _ h => h.differentiableAt,
    hD.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)⟩

lemma multiply_exp_jet (L : P.Exponential) (X Y : E) :
    Jet (fun t : ℝ => P.e (L.exp (t • X) * L.exp (t • Y))) := by
  let y := fun t : ℝ => (P.e (L.exp (t • X)), P.e (L.exp (t • Y)))
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  have hy : Jet y := (exp_jet L X).pair (exp_jet L Y)
  have he : y 0 = (0,0) :=
    Prod.ext ((congrArg P.e (L.tangent X).start).trans P.centre)
      ((congrArg P.e (L.tangent Y).start).trans P.centre)
  have hm : ContDiffAt ℝ ∞ m (y 0) := by rw [he];exact prod_smooth P
  apply (hy.comp hm).congr
  filter_upwards [(L.tangent X).inverse_chart,(L.tangent Y).inverse_chart] with s hs hs'
  simp only [Function.comp_apply,y,m,hs,hs']

/-- Intrinsic covariant acceleration in geodesic coordinates. Compare
second derivatives of all smooth functions with their second derivatives
on a geodesic of identical velocity. The difference is a genuine tangent,
represented by any curve β with that velocity. -/
def OrbitAcceleration (R : P.RealForm K)
    (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ)
    (p : ℝ → G ⧸ K) (b : P.lie K) : Prop :=
  ∃ (L : P.Exponential) (g : G) (ξ : P.lie K) (β : ℝ → G ⧸ K),
    let X := P.axisMap K ξ
    let σ := cartanPath K L g X
    IsAffineGeodesic R m σ ∧ σ 0 = p 0 ∧
    QuotientVelocity R p (dProject R g X) ∧
    β 0 = p 0 ∧ QuotientVelocity R β b ∧
    ∀ f : G ⧸ K → ℝ, P.SmoothTest K f →
      deriv (deriv (f ∘ p)) 0 - deriv (deriv (f ∘ σ)) 0 = deriv (f ∘ β) 0

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

lemma acceleration_exists (R : P.RealForm K)
    (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ)
    (L : P.Exponential)
    (hexp : ∀ Z : E, Z ∈ P.lie K → ∀ t : ℝ, L.exp (t • Z) ∈ K)
    (hgeo : ∀ (g : G) (ξ : P.lie K), IsAffineGeodesic R m
      (cartanPath K L g (P.axisMap K ξ)))
    {p : ℝ → G ⧸ K} (hp : P.PlotAt p 0) :
    ∃ b, OrbitAcceleration R m p b := by
  obtain ⟨s,hs,he⟩ := hp
  let g := s 0
  let x := fun t => P.e (g⁻¹ * s t)
  let X := deriv x 0
  have hc : P.Curve (fun t => g⁻¹ * s t) X :=
    ⟨inv_mul_cancel _,continuousAt_const.mul hs.1,
      (hs.2.differentiableAt (by simp)).hasDerivAt⟩
  have h0 := lifted_start hc he
  obtain ⟨ξ,hξ⟩ := (axis_bijective R g).2 (dProject R g X)
  let U := P.axisMap K ξ
  let W := X-U
  have hw : W ∈ P.lie K := by
    rw [← dProject_zero R g]
    exact (map_sub (dProject R g) X U).trans (sub_eq_zero.mpr hξ.symm)
  let y := fun t : ℝ => P.e (L.exp (t • U) * L.exp (t • W))
  have hy : P.Curve (fun t : ℝ => L.exp (t • U) * L.exp (t • W)) X := by
    have h := (L.tangent U).mul (L.tangent W)
    rwa [show U + W = X by dsimp only [W];abel] at h
  let Z := deriv (deriv x) 0 - deriv (deriv y) 0
  have hb := path_initial R L g Z
  refine ⟨dProject R g Z,L,g,ξ,cartanPath K L g Z,
    hgeo g ξ,(path_initial R L g U).1.trans h0.symm,?_,hb.1.trans h0.symm,hb.2,?_⟩
  · exact ⟨g,s,X,hc,he,hξ.symm⟩
  intro f hf
  let F := fun a => f (project K (g * a))
  let Φ := fun z => F (P.e.symm z)
  have hpx : f ∘ p =ᶠ[𝓝 0] Φ ∘ x := by
    filter_upwards [he,hc.inverse_chart] with t ht ht'
    simp only [Function.comp_apply,Φ,F,x,ht,ht',mul_inv_cancel_left]
  have hpy : f ∘ cartanPath K L g U =ᶠ[𝓝 0] Φ ∘ y := by
    filter_upwards [hy.inverse_chart] with t ht
    simp only [Function.comp_apply,Φ,F,y,ht,cartanPath]
    apply congrArg f
    apply (project_eq K _ _).mpr
    rw [← mul_assoc g,inv_mul_cancel_left]
    exact hexp W hw t
  have hchain : HasDerivAt (f ∘ cartanPath K L g Z) (fderiv ℝ Φ 0 Z) 0 :=
    (L.tangent Z).chain F ((hf g).differentiableAt (by simp))
  rw [hpx.deriv.deriv_eq,hpy.deriv.deriv_eq,hchain.deriv]
  exact second_difference (smooth_jet hs.2) (multiply_exp_jet L U W) (hf g)
    ((congrArg P.e hc.start).trans P.centre) ((congrArg P.e hy.start).trans P.centre)
    (hc.speed.deriv.trans hy.speed.deriv.symm)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Coefficient description of Mabuchi acceleration. In the paper's
potential coordinates φ the velocity is φ' = 2u. Hence the Christoffel
term for φ is 2 grad(u)·grad(u). The output w is in full potential units.
Normalization determines w uniquely on a connected compact fiber. -/
def AmbientAcceleration (γ : ℝ → Forms n Y) (w : Y → ℝ) : Prop :=
  SmoothPotential (n := n) w ∧ (∫ y, w y ∂volumeOf (γ 0)) = 0 ∧
  ∃ u : Y → ℝ, SmoothPotential (n := n) u ∧ (∫ y, u y ∂volumeOf (γ 0)) = 0 ∧
    (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
       HasDerivAt (fun t => γ t c z a b) (2 * ddc u c z a b) 0) ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
       deriv (deriv (fun t => γ t c z a b)) 0 -
         2 * ddc (gradientAction (γ 0) u u) c z a b = ddc w c z a b

lemma AmbientAcceleration.unique [ConnectedSpace Y] {γ : ℝ → Forms n Y}
    (h : Kahler (γ 0)) {w w' : Y → ℝ}
    (hw : AmbientAcceleration γ w) (hw' : AmbientAcceleration γ w') : w = w' := by
  obtain ⟨hs,hn,u,hu,hu0,hv,he⟩ := hw
  obtain ⟨hs',hn',u',hu',hu0',hv',he'⟩ := hw'
  have ht : SameTangent (n := n) u u' :=
    fun c z hz a b => (hv c z hz a b).unique (hv' c z hz a b)
  have huEq : u = u' := by
    apply normalizedPotential_unique h u u' hu hu' hu0 hu0'
    intro c z hz a b
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (ht c z hz a b)
  subst u'
  apply normalizedPotential_unique h w w' hs hs' hn hn'
  intro c z hz a b
  rw [← he c z hz a b,← he' c z hz a b]


variable {Ω : Forms n Y} {A : HolAction P n Y}
open KillingAtOrigin

/-- Centered tangent realization of the actual orbit and its pulled-back L²
metric. This structure is constructed from the hypotheses below. -/
structure Induced (A : HolAction P n Y) (Ω : Forms n Y)
    (R : P.RealForm (A.stabilizer Ω)) where
  D : G ⧸ A.stabilizer Ω → P.lie (A.stabilizer Ω) →ₗ[ℝ] (Y → ℝ)
  m : G ⧸ A.stabilizer Ω → P.lie (A.stabilizer Ω) →ₗ[ℝ] P.lie (A.stabilizer Ω) →ₗ[ℝ] ℝ
  inClass : ∀ q, PotentialClass Ω (formOrbit A Ω q)
  equiv : ∀ g q, formOrbit A Ω (left g q) = A.orbit (formOrbit A Ω q) g
  normalized : ∀ q v, SmoothPotential (n := n) (D q v) ∧
    (∫ y, D q v y ∂volumeOf (formOrbit A Ω q)) = 0
  injective : ∀ q, Function.Injective (D q)
  differential : ∀ {p : ℝ → G ⧸ A.stabilizer Ω} {v}, QuotientVelocity R p v →
    Velocity (fun t => formOrbit A Ω (p t)) (ddc (D (p 0) v))
  pairing : ∀ q v w, m q v w = orbitL2Pairing (formOrbit A Ω q) (D q v) (D q w)
  symmetric : ∀ q v w, m q v w = m q w v
  smooth : ∀ (g : G) (U V : E), ContDiff ℝ ∞ (fun z : E =>
    let a := g * P.e.symm z
    m (project (A.stabilizer Ω) a) (dProject R a U) (dProject R a V))
  positive : ∀ q v, v ≠ 0 → 0 < m q v v
  invariant : IsInvariant R m
  geodesic : ∀ (L : P.Exponential) g ξ,
    IsAffineGeodesic R m (cartanPath (A.stabilizer Ω) L g (P.axisMap (A.stabilizer Ω) ξ))

variable [ConnectedSpace Y] {R : P.RealForm (A.stabilizer Ω)}

lemma induced_exists (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω) :
    Nonempty (Induced A Ω R) := by
  obtain ⟨_,_,_,J,_,hj,_,_,_,he,_,D,m,_,hn,_,hinj,_,hd,hpair,_,hsm,hs,hpos,hi,_,hg⟩ :=
    orbit_on_forms A Ω h R M
  refine ⟨⟨D,m,?_,he,hn,hinj,?_,?_,hs,hsm,hpos,hi,?_⟩⟩
  · intro q
    rw [← hj q]
    exact (J q).property
  · intro p v hp
    simpa only [hj] using hd p v hp
  · intro q v w
    simpa only [hj] using hpair q v w
  · intro L g ξ
    exact (((hg g).2 L).1 ξ).2.2

/-- Direct scalar test on the orbit. No choice of singular cocycle occurs. -/
lemma coefficient_test (h : Kahler Ω) (c : Patch n Y) (z u v : Coord n) :
    P.SmoothTest (A.stabilizer Ω) (fun q => formOrbit A Ω q c z u v) := by
  intro a
  simp only [formOrbit_project,A.orbit_mul]
  exact A.coefficient_at h (move (A.back a) c) z u v

/-- A geodesic equation in normalized velocity potentials, expressed
without picking a reference potential of the point. -/
def ParallelVelocity (γ : ℝ → Forms n Y) (u : ℝ → Y → ℝ) : Prop :=
  SmoothAlong (n := n) univ u ∧
  (∀ t, SmoothPotential (n := n) (u t) ∧ (∫ y, u t y ∂volumeOf (γ t)) = 0) ∧
  (∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
    HasDerivAt (fun s => γ s c z a b) (2 * ddc (u t) c z a b) t) ∧
  (∀ t, covariant gradientAction γ u u t = 0)

omit [ConnectedSpace Y] in
lemma ambient_geodesic_second {γ : ℝ → Forms n Y}
    {u : ℝ → Y → ℝ} (hc : ParallelVelocity γ u)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    deriv (deriv (fun t => γ t c z a b)) 0 =
      2 * ddc (gradientAction (γ 0) (u 0) (u 0)) c z a b := by
  have he := hasDerivAt_realDDC hc.1 (t := 0) univ_mem c z hz a b
  have hd : timePotential u 0 = gradientAction (γ 0) (u 0) (u 0) :=
    sub_eq_zero.mp (hc.2.2.2 0)
  rw [hd] at he
  apply HasDerivAt.deriv
  apply he.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => (hc.2.2.1 t c z hz a b).deriv

lemma translated_geodesics (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) (L : P.Exponential) (g : G) (ξ : P.lie (A.stabilizer Ω)) :
    let σ := cartanPath (A.stabilizer Ω) L g (P.axisMap (A.stabilizer Ω) ξ)
    IsAffineGeodesic R I.m σ ∧ ∃ u, ParallelVelocity (formOrbit A Ω ∘ σ) u := by
  obtain ⟨_,_,_,hflow⟩ := hamiltonianImaginaryFlowGeodesic P A Ω h R M
  obtain ⟨u,_,_,hs,hn,hγ,hflat,_⟩ := hflow L g ξ
  refine ⟨I.geodesic L g ξ, u, ?_⟩
  have he : formOrbit A Ω ∘ cartanPath (A.stabilizer Ω) L g (P.axisMap (A.stabilizer Ω) ξ) =
      fun t : ℝ => A.orbit Ω (g * L.exp (t • (Complex.I • (ξ:E)))) := by
    funext t
    exact formOrbit_project _ _ _
  rw [he]
  exact ⟨hs,fun t => ⟨(hn t).1,(hn t).2.2.2.2⟩,fun t c z hz => (hγ t c z hz).1,hflat⟩

/-- The full acceleration, including its normal part, agrees with the
pushforward for every lifted curve. No premise about second forms is used. -/
theorem identify_accelerations (h : Kahler Ω)
    (M : MomentMap A Ω) (I : Induced A Ω R)
    {p : ℝ → G ⧸ A.stabilizer Ω} {b : P.lie (A.stabilizer Ω)}
    (hb : OrbitAcceleration R I.m p b) :
    AmbientAcceleration (formOrbit A Ω ∘ p) (I.D (p 0) b) := by
  obtain ⟨L,g,ξ,β,_,he,hp,hβ,hb',hd⟩ := hb
  let σ := cartanPath (A.stabilizer Ω) L g (P.axisMap (A.stabilizer Ω) ξ)
  let γ := formOrbit A Ω ∘ σ
  obtain ⟨_,u,hc⟩ := translated_geodesics h M I L g ξ
  have he' : γ 0 = (formOrbit A Ω ∘ p) 0 := congrArg (formOrbit A Ω) he
  have hp' := I.differential hp
  have hσ := I.differential (path_initial R L g (P.axisMap (A.stabilizer Ω) ξ)).2
  have hb'' := I.differential hb'
  rw [hβ] at hb''
  refine ⟨(I.normalized _ _).1,(I.normalized _ _).2,u 0,
    (hc.2.1 0).1,?_,?_,?_⟩
  · rw [← he']
    exact (hc.2.1 0).2
  · intro c z hz a b'
    have hcomp := (hσ c z hz a b').unique (hc.2.2.1 0 c z hz a b')
    rw [he] at hcomp
    rw [← hcomp]
    exact hp' c z hz a b'
  · intro c z hz a b'
    have hsecond := ambient_geodesic_second hc c z hz a b'
    change deriv (deriv (fun t => γ t c z a b')) 0 =
      2 * ddc (gradientAction (γ 0) (u 0) (u 0)) c z a b' at hsecond
    rw [he'] at hsecond
    rw [← hsecond]
    exact (hd _ (coefficient_test (A := A) h c z a b')).trans (hb'' c z hz a b').deriv

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
lemma injective_orbit (A : HolAction P n Y) (Ω : Forms n Y) :
    Function.Injective (formOrbit A Ω) := by
  intro p q he
  have he' : A.orbit Ω (rep p) = A.orbit Ω (rep q) := he
  apply (project_rep p).symm.trans
  apply Eq.trans _ (project_rep q)
  apply (project_eq _ _ _).mpr
  change A.orbit Ω ((rep p)⁻¹ * rep q) = Ω
  rw [A.orbit_mul,← he',← A.orbit_mul,inv_mul_cancel,A.orbit_one]

omit [ConnectedSpace Y] in
lemma existence (h : Kahler Ω) (I : Induced A Ω R)
    {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0) :
    ∃ b, OrbitAcceleration R I.m p b := by
  obtain ⟨L⟩ := exponential_nonempty P
  exact acceleration_exists R I.m L
    (fun Z hZ => (A.exp_iff h L Z).mp (A.dF_lie h hZ)) (I.geodesic L) hp

lemma orbit_unique (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {p : ℝ → G ⧸ A.stabilizer Ω} {b b' : P.lie (A.stabilizer Ω)}
    (hb : OrbitAcceleration R I.m p b) (hb' : OrbitAcceleration R I.m p b') : b = b' :=
  I.injective (p 0)
    ((identify_accelerations h M I hb).unique (I.inClass (p 0)).2.1
      (identify_accelerations h M I hb'))
/-- First derivative in full potential units. -/
def AmbientSpeed (γ : ℝ → Forms n Y) (v : Y → ℝ) : Prop :=
  SmoothPotential (n := n) v ∧ (∫ y, v y ∂volumeOf (γ 0)) = 0 ∧
    Velocity γ (ddc v)

lemma AmbientSpeed.unique {γ : ℝ → Forms n Y} {v w : Y → ℝ}
    (hk : Kahler (γ 0)) (hv : AmbientSpeed γ v) (hw : AmbientSpeed γ w) : v = w :=
  normalizedPotential_unique hk v w hv.1 hw.1 hv.2.1 hw.2.1
    (fun c z hz a b => (hv.2.2 c z hz a b).unique (hw.2.2 c z hz a b))

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet (MetricAtlas SheetCover)
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

def ray (C : SheetCover B Γ U) (x : U) (v : Rn d) (t : ℝ) : U :=
  C.turn x • C.lift (C.proj x) (B.c (C.proj x) (C.proj x) + t • v)

lemma ray_zero (C : SheetCover B Γ U) (x : U) (v : Rn d) : ray C x v 0 = x := by
  rw [ray,zero_smul,add_zero,C.turn_spec]

def SmoothReduction (C : SheetCover B Γ U) (P : LieChart G E) (f : U → G ⧸ K) : Prop :=
  ∀ i a z, z ∈ (B.c i).target →
    P.PlotAt (fun y => f ((a : Γ) • C.lift i y)) z

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma directions {C : SheetCover B Γ U} {f : U → G ⧸ K}
    (hf : SmoothReduction C P f) (x : U) (v : Rn d) :
    P.PlotAt (f ∘ ray C x v) 0 := by
  let i := C.proj x
  let z := B.c i i
  let r := fun t : ℝ => z + t • v
  have hr : ContDiffAt ℝ ∞ r 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hr0 : r 0 = z := by simp [r]
  have hz : r 0 ∈ (B.c i).target := hr0.symm ▸ (B.c i).map_source (B.center i)
  obtain ⟨s,hs,he⟩ := hf i (C.turn x) (r 0) hz
  refine ⟨s ∘ r,⟨hs.1.comp hr.continuousAt,hs.2.comp _ hr⟩,?_⟩
  exact hr.continuousAt.eventually he

abbrev unitVec (a : Fin d) : Rn d := Pi.single a 1

/-- The trace in arbitrary source coordinates. Polarize the covariant
second derivatives Q(v), then add the first-order divergence term of
the Laplace–Beltrami operator. B.g is contravariant, B.rho the Riemannian
density. This includes off-diagonal terms and non-normal coordinates. -/
def tension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : MetricAtlas d μ) (i : S) (D Q : Rn d → V) : V :=
  let z := B.c i i
  ∑ a, ∑ b,
    ((B.g i z a b / 2) • (Q (unitVec a + unitVec b) - Q (unitVec a) - Q (unitVec b)) +
      ((B.rho i z)⁻¹ * fderiv ℝ (B.coefficient i a b) z (unitVec a)) • D (unitVec b))

lemma trace_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (J : V →ₗ[ℝ] W)
    (B : MetricAtlas d μ) (i : S) (D Q : Rn d → V) :
    J (tension B i D Q) = tension B i (J ∘ D) (J ∘ Q) := by
  simp only [tension,Function.comp_apply,map_sum,map_add,map_sub,map_smul]

/-- Vanishing of the intrinsic tension in every lifted source chart. -/
def IntrinsicEquation (C : SheetCover B Γ U) (R : P.RealForm K)
    (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ) (f : U → G ⧸ K) : Prop :=
  ∀ x, ∃ D Q : Rn d → P.lie K,
    (∀ v, QuotientVelocity R (f ∘ ray C x v) (D v)) ∧
    (∀ v, OrbitAcceleration R m (f ∘ ray C x v) (Q v)) ∧
    tension B (C.proj x) D Q = 0

/-- The ambient equation in forms. All derivatives are taken in the full
space, independently of any orbit or reduction. -/
def MabuchiEquation (C : SheetCover B Γ U) (F : U → Forms n Y) : Prop :=
  ∀ x, ∃ D Q : Rn d → Y → ℝ,
    (∀ v, AmbientSpeed (F ∘ ray C x v) (D v)) ∧
    (∀ v, AmbientAcceleration (F ∘ ray C x v) (Q v)) ∧
    tension B (C.proj x) D Q = 0

variable {C : SheetCover B Γ U}
lemma equation_iff (h : Kahler Ω)
    (M : MomentMap A Ω) (I : Induced A Ω R) {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f) :
    IntrinsicEquation C R I.m f ↔
      MabuchiEquation C (formOrbit A Ω ∘ f) := by
  apply forall_congr'
  intro x
  let F := formOrbit A Ω ∘ f
  let J := I.D (f x)
  have h₁ (v : Rn d) (b : P.lie (A.stabilizer Ω))
      (hv : QuotientVelocity R (f ∘ ray C x v) b) :
      AmbientSpeed (F ∘ ray C x v) (J b) := by
    have hq := I.differential hv
    change Velocity (F ∘ ray C x v) (ddc (I.D (f (ray C x v 0)) b)) at hq
    rw [ray_zero] at hq
    refine ⟨(I.normalized _ _).1,?_,hq⟩
    rw [Function.comp_apply,ray_zero]
    exact (I.normalized _ _).2
  have h₂ (v : Rn d) (b : P.lie (A.stabilizer Ω))
      (hv : OrbitAcceleration R I.m (f ∘ ray C x v) b) :
      AmbientAcceleration (F ∘ ray C x v) (J b) := by
    have hq := identify_accelerations h M I hv
    change AmbientAcceleration (F ∘ ray C x v) (I.D (f (ray C x v 0)) b) at hq
    rwa [ray_zero] at hq
  constructor
  · rintro ⟨D,Q,hD,hQ,he⟩
    refine ⟨J ∘ D,J ∘ Q,fun v => h₁ v _ (hD v),fun v => h₂ v _ (hQ v),?_⟩
    rw [← trace_map,he,map_zero]
  · rintro ⟨dF,qF,hdF,hqF,he⟩
    choose D hD using (fun v => plot_velocity R (directions hf x v))
    choose Q hQ using (fun v => existence h I (directions hf x v))
    have heD : J ∘ D = dF := by
      funext v
      exact (h₁ v _ (hD v)).unique (I.inClass (f (ray C x v 0))).2.1 (hdF v)
    have heQ : J ∘ Q = qF := by
      funext v
      exact (h₂ v _ (hQ v)).unique (I.inClass (f (ray C x v 0))).2.1 (hqF v)
    refine ⟨D,Q,hD,hQ,?_⟩
    apply (show Function.Injective J from I.injective (f x))
    rw [trace_map,heD,heQ,he,map_zero]

/-- The orbit relation is pointwise, with no global choice of group lift. -/
lemma orbit_range (A : HolAction P n Y) (Ω : Forms n Y) :
    Set.range (formOrbit A Ω) = Set.range (A.orbit Ω) := by
  ext k
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨rep q,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨project (A.stabilizer Ω) g,formOrbit_project _ _ _⟩

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ConnectedSpace Y] [TopologicalSpace U] in
/-- Equivariance is independent of whether the reduction or its
associated family of forms is used. -/
lemma equivariance (I : Induced A Ω R) (ρ : Γ →* G)
    (f : U → G ⧸ A.stabilizer Ω) :
    (∀ (a : Γ) (x : U), f (a • x) = left (ρ a) (f x)) ↔
      ∀ (a : Γ) (x : U), formOrbit A Ω (f (a • x)) =
        A.orbit (formOrbit A Ω (f x)) (ρ a) := by
  constructor
  · intro hf a x
    rw [hf,I.equiv]
  · intro hf a x
    exact injective_orbit A Ω ((hf a x).trans (I.equiv _ _).symm)


/-- Every curve with zero intrinsic acceleration has zero ambient acceleration and
conversely. -/
lemma zero_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {p : ℝ → G ⧸ A.stabilizer Ω} (hp : P.PlotAt p 0) :
    OrbitAcceleration R I.m p 0 ↔ AmbientAcceleration (formOrbit A Ω ∘ p) 0 := by
  constructor
  · intro hg
    simpa only [map_zero] using identify_accelerations h M I hg
  · intro h0
    obtain ⟨b,hb⟩ := existence h I hp
    have he := (identify_accelerations h M I hb).unique (I.inClass (p 0)).2.1 h0
    have he' : b = 0 := I.injective (p 0) (he.trans (map_zero _).symm)
    rwa [← he']


end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
