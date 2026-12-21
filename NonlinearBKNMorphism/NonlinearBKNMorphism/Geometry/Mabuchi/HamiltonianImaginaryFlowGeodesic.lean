import NonlinearBKNMorphism.Geometry.Mabuchi.InducedOrbitGeodesics
import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiDerivativeOnPotentials
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Proposition 5.27,
using the Hamiltonian geodesic calculation of Mabuchi (1987), Theorem 3.5.
The action is represented by inverse pullback. The orbit differential uses
`ddc`, whereas the real velocity convention uses `2 * ddc`. Consequently
we take half of the orbit potential. Moving the coordinate patch absorbs
both the initial translation and the flow up to the time of differentiation.

For arbitrary Kähler base forms we normalize with the real metric determinant
measure of KahlerMeasure. Its chart restriction is proved below. For every
reference class containing the base form we also give the FormCurve and
connection representatives of MabuchiDerivativeOnPotentials. The two
velocity potentials differ by a single constant independent of time.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi

open Orbit (LieChart HolAction MomentMap)
open Orbit.LieChart IntegralTransport PotentialConnection

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace HamiltonianFlow

open Orbit

private lemma shiftTime {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {s : ℝ} {v : W}
    (h : HasDerivAt (fun r => f (s + r)) v 0) : HasDerivAt f v s := by
  let τ : ℝ → ℝ := fun r => r - s
  have h₁ : HasDerivAt (fun r => f (s + r)) v (τ s) := by
    simpa only [τ, sub_self] using h
  have h₂ : HasDerivAt τ 1 s := (hasDerivAt_id' s).sub_const s
  have hc (r : ℝ) : s + (r - s) = r := by abel
  simpa only [Function.comp_def, τ, hc, one_smul] using h₁.scomp s h₂

private lemma smoothFromEvaluations
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {m : WithTop ℕ∞} {F : U → V →L[ℝ] W} {x : U}
    (h : ∀ v : V, ContDiffAt ℝ m (fun y => F y v) x) :
    ContDiffAt ℝ m F x := by
  classical
  let b := Module.finBasis ℝ V
  let R : (Fin (Module.finrank ℝ V) → W) →ₗ[ℝ] (V →L[ℝ] W) :=
    { toFun := fun z => (b.constr ℝ z).toContinuousLinearMap
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro v
        change b.constr ℝ (p + q) v = (b.constr ℝ p + b.constr ℝ q) v
        rw [map_add]
      map_smul' := by
        intro a p
        apply ContinuousLinearMap.ext
        intro v
        change b.constr ℝ (a • p) v = (a • b.constr ℝ p) v
        rw [map_smul] }
  let vals : U → Fin (Module.finrank ℝ V) → W := fun y i => F y (b i)
  have hr : F = R.toContinuousLinearMap ∘ vals := by
    funext y
    have he : (F y).toLinearMap = b.constr ℝ (vals y) := by
      apply b.ext
      intro i
      simp [vals]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v
  have hs : ContDiffAt ℝ m vals x := contDiffAt_pi.mpr fun i => h (b i)
  rw [hr]
  exact R.toContinuousLinearMap.contDiff.contDiffAt.comp x hs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E}

private lemma localProductSmooth (P : LieChart G E) :
    ContDiffAt ℝ ∞ (fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)) (0,0) := by
  first
  | cases P
    assumption
  | have hc : ContDiffAt ℂ ∞
        (fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)) (0,0) := by
      cases P
      first
      | assumption
      | refine ContDiffAt.of_le ?_ le_top
        assumption
    first
    | exact hc.restrict_scalars ℝ
    | exact hc.restrictScalars ℝ

private lemma expStart (L : P.Exponential) (X : E) :
    L.exp ((0 : ℝ) • X) = 1 := (L.tangent X).start

/- The exponential interface gives its first derivative at zero. The
one-parameter subgroup law expresses its derivative at nearby times
through the differential of multiplication, giving smoothness by induction. -/
private lemma exponentialChartSmooth (L : P.Exponential) (X : E) :
    ContDiffAt ℝ ∞ (fun t : ℝ => P.e (L.exp (t • X))) 0 := by
  let f := fun t : ℝ => P.e (L.exp (t • X))
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  let D := fun t : ℝ => fderiv ℝ m (f t,0) (0,X)
  have h0 : f 0 = 0 := by simp only [f, expStart, P.centre]
  have hf : HasDerivAt f X 0 := (L.tangent X).speed
  have hm : ContDiffAt ℝ ∞ m (0,0) := localProductSmooth P
  have hnear : ∀ᶠ p in 𝓝 ((0 : E),(0 : E)), DifferentiableAt ℝ m p := by
    have h1 : ContDiffAt ℝ 1 m (0,0) := hm.of_le (by simp)
    exact (h1.eventually (by simp)).mono fun _ hp => hp.differentiableAt_one
  have hpair : Tendsto (fun s : ℝ => (f s,(0 : E))) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [ContinuousAt, h0] using
      (show ContinuousAt (fun s : ℝ => (f s,(0 : E))) 0 from
        hf.continuousAt.prodMk continuousAt_const)
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (D s) s := by
    filter_upwards [hpair.eventually hnear, (L.tangent X).inverse_chart] with s hs hi
    apply shiftTime
    have hp : HasDerivAt (fun t => (f s,f t)) (0,X) 0 :=
      pair_speed (hasDerivAt_const (0 : ℝ) (f s)) hf
    have hms : DifferentiableAt ℝ m (f s,f 0) := by
      rw [h0]
      exact hs
    have hc := hms.hasFDerivAt.comp_hasDerivAt 0 hp
    rw [h0] at hc
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(L.tangent X).inverse_chart] with t ht
    change P.e (L.exp ((s+t) • X)) =
      P.e (P.e.symm (P.e (L.exp (s • X))) * P.e.symm (P.e (L.exp (t • X))))
    rw [hi, ht, L.add_time]
  change ContDiffAt ℝ ∞ f 0
  apply contDiffAt_infty.mpr
  intro k
  induction k with
  | zero =>
    let S := {s : ℝ | HasDerivAt f (D s) s}
    have hS : ContinuousOn f S := fun s hs =>
      (show HasDerivAt f (D s) s from hs).continuousAt.continuousWithinAt
    have hC : ContDiffOn ℝ 0 f S := contDiffOn_zero.mpr hS
    simpa only [Nat.cast_zero] using hC.contDiffAt (show S ∈ 𝓝 (0 : ℝ) from hd)
  | succ k ih =>
    let j : ℝ → E × E := fun s => (f s,0)
    have hm' : ContDiffAt ℝ k (fderiv ℝ m) (j 0) := by
      simp only [j, h0]
      exact (show ContDiffAt ℝ ∞ (fderiv ℝ m) (0,0) from
        hm.fderiv_right (by simp)).of_le (by simp)
    have hp : ContDiffAt ℝ k j 0 := ih.prodMk contDiffAt_const
    have hD : ContDiffAt ℝ k D 0 :=
      (hm'.comp (0 : ℝ) hp).clm_apply contDiffAt_const
    have hre : ContDiffAt ℝ k (fderiv ℝ f) 0 := by
      apply smoothFromEvaluations
      intro r
      have hr : ContDiffAt ℝ k (fun s => r • D s) 0 := contDiffAt_const.smul hD
      refine hr.congr_of_eventuallyEq ?_
      filter_upwards [hd] with s hs
      rw [hs.hasFDerivAt.fderiv] <;> rfl
    have he : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
      hd.mono fun _ h => h.differentiableAt
    have hloc : ∃ S ∈ 𝓝 (0 : ℝ), ∀ s ∈ S, HasFDerivAt f (fderiv ℝ f s) s := by
      refine ⟨{s : ℝ | DifferentiableAt ℝ f s}, he, ?_⟩
      intro s hs
      exact (show DifferentiableAt ℝ f s from hs).hasFDerivAt
    simpa only [Nat.cast_succ] using
      (contDiffAt_succ_iff_hasFDerivAt (n := k) (𝕜 := ℝ) (f := f) (x := (0 : ℝ))).2
        ⟨fderiv ℝ f, hloc, hre⟩

private def ray (L : P.Exponential) (g : G) (X : E) (s : ℝ) : G :=
  g * L.exp (s • X)

private lemma ray_add (L : P.Exponential) (g : G) (X : E) (s r : ℝ) :
    ray L g X (s+r) = ray L g X s * L.exp (r • X) := by
  simp only [ray, L.add_time, mul_assoc]

private lemma ray_factor (L : P.Exponential) (g : G) (X : E) (s r : ℝ) :
    ray L g X r = ray L g X s * L.exp ((r-s) • X) := by
  rw [← ray_add, show s + (r-s) = r by abel]

private lemma rayContinuous (L : P.Exponential) (g : G) (X : E) :
    Continuous (ray L g X) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have ht : ContinuousAt (fun r : ℝ => r-s) s := continuousAt_id.sub continuousAt_const
  have he : ContinuousAt (fun r : ℝ => L.exp (r • X)) (s-s) := by
    rw [sub_self]
    exact (L.tangent X).cont
  rw [show ray L g X = (fun r => ray L g X s * L.exp ((r-s) • X)) from
    funext (ray_factor L g X s)]
  have hc : ContinuousAt ((fun t : ℝ => L.exp (t • X)) ∘ (fun r : ℝ => r - s)) s :=
    Filter.Tendsto.comp he ht
  exact continuousAt_const.mul hc

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

private lemma smoothTranslate (A : HolAction P n Y) (L : P.Exponential) (g : G) (X : E)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : G → Patch n Y → Coord n → W)
    (hm : ∀ a b c z, F (a*b) c z = F b (move (A.back a) c) z)
    (hf : ∀ (c : Patch n Y) z, z ∈ c.dom → ContDiffAt ℝ ∞
      (fun p : E × Coord n => F (P.e.symm p.1) c p.2) (0,z))
    (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => F (ray L g X p.1) c p.2)
      (univ ×ˢ c.dom) := by
  rintro ⟨s,z⟩ hs
  apply ContDiffAt.contDiffWithinAt
  let d := move (A.back (ray L g X s)) c
  let i := fun p : ℝ × Coord n => (P.e (L.exp ((p.1-s) • X)),p.2)
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => p.1-s) (s,z) :=
    contDiffAt_fst.sub contDiffAt_const
  let τ : ℝ × Coord n → ℝ := fun p => p.1-s
  have h₂ : ContDiffAt ℝ ∞ (fun r : ℝ => P.e (L.exp (r • X))) (τ (s,z)) := by
    simpa only [τ, sub_self] using exponentialChartSmooth L X
  have hi : ContDiffAt ℝ ∞ i (s,z) := (h₂.comp (s,z) h₁).prodMk contDiffAt_snd
  have hbase : ContDiffAt ℝ ∞
      (fun p : E × Coord n => F (P.e.symm p.1) d p.2) (i (s,z)) := by
    have hi0 : i (s,z) = (0,z) := by simp only [i, sub_self, expStart, P.centre]
    rw [hi0]
    exact hf d z hs.2
  refine (hbase.comp _ hi).congr_of_eventuallyEq ?_
  have hsub : Tendsto (fun p : ℝ × Coord n => p.1-s) (𝓝 (s,z)) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self] using h₁.continuousAt
  filter_upwards [hsub.eventually (L.tangent X).inverse_chart] with p hp
  change F (ray L g X p.1) c p.2 =
    F (P.e.symm (P.e (L.exp ((p.1-s) • X)))) d p.2
  rw [hp, ray_factor L g X s p.1, hm]

private lemma formRegular (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (L : P.Exponential) (g : G) (X : E) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => A.orbit Ω (ray L g X p.1) c p.2)
      (univ ×ˢ c.dom) := by
  refine smoothTranslate A L g X (fun a d z => A.orbit Ω a d z)
    (fun a b d z => congrArg (fun B : Forms n Y => B d z) (A.orbit_mul Ω a b)) ?_ c
  intro d z hz
  apply smoothFromEvaluations
  intro v
  apply smoothFromEvaluations
  intro w
  exact A.coefficient_smooth hΩ d z hz v w

private lemma functionGerm (A : HolAction P n Y) (f : Y → ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    (fun p : E × Coord n => f ((A.back (P.e.symm p.1)).e (c.param p.2))) =ᶠ[𝓝 (0,z)]
      ((f ∘ c.param) ∘ A.coord c) := by
  have hfst : Tendsto Prod.fst (𝓝 ((0 : E),z)) (𝓝 0) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 ((0 : E),z)) (𝓝 z) := continuousAt_snd
  have h₁ : ContinuousAt (fun p : E × Coord n => P.e.symm p.1) (0,z) :=
    Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) hfst
  have h₂ : ContinuousAt (fun p : E × Coord n => c.param p.2) (0,z) :=
    Filter.Tendsto.comp (c.hol z hz).continuousAt hsnd
  have hs : ContinuousAt (fun p : E × Coord n => (P.e.symm p.1,c.param p.2)) (0,z) :=
    h₁.prodMk h₂
  have hact : ContinuousAt (fun p : E × Coord n =>
      (A.back (P.e.symm p.1)).e (c.param p.2)) (0,z) := A.joint.continuousAt.comp hs
  have hm : (A.back (P.e.symm 0)).e (c.param z) ∈ c.param '' c.dom := by
    rw [P.symm_zero, A.one]
    exact ⟨z,hz,rfl⟩
  filter_upwards [hact (c.openImage.mem_nhds hm)] with p hp
  obtain ⟨w,hw,hew⟩ := hp
  change c.param w = (A.back (P.e.symm p.1)).e (c.param p.2) at hew
  have hcoord : A.coord c p = w := by
    simpa only [HolAction.coord, actionCoordinate, move, Function.comp_apply,
      P.symm_zero, A.one, ← hew] using A.coord_zero c w hw
  exact congrArg f (hew.symm.trans (congrArg c.param hcoord.symm))

private lemma pulledSmooth (A : HolAction P n Y) (a : G) {f : Y → ℝ}
    (hf : SmoothPotential (n := n) f) :
    SmoothPotential (n := n) (fun y => f ((A.back a).e y)) := by
  have hc : Continuous (fun y : Y => (a,y)) := continuous_const.prodMk continuous_id
  exact ⟨hf.1.comp (A.joint.comp hc), fun c => hf.2 (move (A.back a) c)⟩

private lemma smoothFunction (A : HolAction P n Y) (L : P.Exponential) (g : G) (X : E)
    {f : Y → ℝ} (hf : SmoothPotential (n := n) f) :
    SmoothAlong (n := n) univ (fun t y => f ((A.back (ray L g X t)).e y)) := by
  have hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => f ((A.back (ray L g X p.1)).e (c.param p.2)))
      (univ ×ˢ c.dom) := by
    refine smoothTranslate A L g X (fun a c z => f ((A.back a).e (c.param z)))
      (fun a b c z => congrArg f (A.mul a b (c.param z))) ?_
    intro c z hz
    have hf' : ContDiffAt ℝ ∞ (f ∘ c.param) (A.coord c (0,z)) := by
      rw [A.coord_zero c z hz]
      exact (hf.2 c).contDiffAt (c.openDom.mem_nhds hz)
    exact (hf'.comp _ (A.regular c z hz).1).congr_of_eventuallyEq
      (functionGerm A f c z hz)
  have hc : Continuous (fun p : ℝ × Y => f ((A.back (ray L g X p.1)).e p.2)) :=
    hf.1.comp (A.joint.comp (((rayContinuous L g X).comp continuous_fst).prodMk continuous_snd))
  first
  | exact hp
  | exact ⟨hc.continuousOn, hp⟩
  | exact ⟨hc, hp⟩
  | exact ⟨fun t _ => (pulledSmooth A (ray L g X t) hf).1, hp⟩
  | exact ⟨fun t _ => pulledSmooth A (ray L g X t) hf, hp⟩

private lemma rateAtIdentity (A : HolAction P n Y) (L : P.Exponential) (X : E)
    {f : Y → ℝ} (hf : SmoothPotential (n := n) f)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasDerivAt (fun r : ℝ => f ((A.back (L.exp (r • X))).e (c.param z)))
      (fderiv ℝ (f ∘ c.param) z (A.field c X z)) 0 := by
  let i : ℝ → E × Coord n := fun r => (P.e (L.exp (r • X)),z)
  have hi : HasDerivAt i (X,0) 0 :=
    pair_speed (L.tangent X).speed (hasDerivAt_const (0 : ℝ) z)
  have h0 : i 0 = (0,z) := by simp only [i, expStart, P.centre]
  have hc : DifferentiableAt ℝ (A.coord c) (i 0) := by
    rw [h0]
    exact (A.regular c z hz).1.differentiableAt (by simp)
  have hd : HasDerivAt (fun r => A.coord c (i r)) (A.field c X z) 0 := by
    have h := hc.hasFDerivAt.comp_hasDerivAt 0 hi
    rw [h0] at h
    exact h
  have he : DifferentiableAt ℝ (f ∘ c.param) (A.coord c (i 0)) := by
    rw [h0, A.coord_zero c z hz]
    exact ((hf.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have hh := he.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h0, A.coord_zero c z hz] at hh
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto i (𝓝 0) (𝓝 (0,z)) := by
    rw [← h0]
    exact hi.continuousAt
  filter_upwards [ht.eventually (functionGerm A f c z hz),
    (L.tangent X).inverse_chart] with r hr hinv
  change f ((A.back (P.e.symm (P.e (L.exp (r • X))))).e (c.param z)) =
    (f ∘ c.param) (A.coord c (i r)) at hr
  rw [hinv] at hr
  exact hr

private lemma movingRate (A : HolAction P n Y) (L : P.Exponential) (g : G) (X : E)
    {f : Y → ℝ} (hf : SmoothPotential (n := n) f) (s : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasDerivAt (fun r => f ((A.back (ray L g X r)).e (c.param z)))
      (fderiv ℝ ((fun y => f ((A.back (ray L g X s)).e y)) ∘ c.param) z
        (A.field (move (A.back (ray L g X s)) c) X z)) s := by
  apply shiftTime
  simp only [ray_add, A.mul]
  exact rateAtIdentity A L X hf (move (A.back (ray L g X s)) c) z hz

private def realPotential (f : Y → ℝ) (k : ℝ) : Y → ℝ :=
  fun y => (1 / 2 : ℝ) * f y - k

private lemma realSmooth {f : Y → ℝ} (hf : SmoothPotential (n := n) f) (k : ℝ) :
    SmoothPotential (n := n) (realPotential f k) := by
  refine ⟨(continuous_const.mul hf.1).sub continuous_const, ?_⟩
  intro c
  exact (contDiffOn_const.mul (hf.2 c)).sub contDiffOn_const

private lemma realDiff {f : Y → ℝ} (hf : SmoothPotential (n := n) f) (k : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    fderiv ℝ (realPotential f k ∘ c.param) z =
      (1 / 2 : ℝ) • fderiv ℝ (f ∘ c.param) z := by
  have hd := ((hf.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  exact ((hd.hasFDerivAt.const_smul (1 / 2 : ℝ)).sub_const k).fderiv

private lemma realDdc {f : Y → ℝ} (hf : SmoothPotential (n := n) f) (k : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (u v : Coord n) :
    ddc f c z u v = 2 * ddc (realPotential f k) c z u v := by
  have hs : ContDiffAt ℝ ∞ (f ∘ c.param) z :=
    (hf.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ c.param)) z :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ c.param)) z from
      hs.fderiv_right (by simp)).differentiableAt (by simp)
  have he : fderiv ℝ (fderiv ℝ (realPotential f k ∘ c.param)) z =
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (f ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine (hd.hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact realDiff hf k c w hw
  simp only [ddc, he, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma formRate (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (L : P.Exponential) (g : G) (X : E) (s k : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (u v : Coord n) :
    HasDerivAt (fun r => A.orbit Ω (ray L g X r) c z u v)
      (2 * ddc (fun y => realPotential (M.potential R X) k
        ((A.back (ray L g X s)).e y)) c z u v) s := by
  let d := move (A.back (ray L g X s)) c
  have hd : A.dF Ω X d z u v =
      2 * ddc (realPotential (M.potential R X) k) d z u v :=
    (M.dF_ddc R hΩ X d z hz u v).trans
      (realDdc (M.potential_smooth R X) k d z hz u v)
  have hr := A.orbit_derivative hΩ (L.tangent X) d z u v
  rw [hd] at hr
  apply shiftTime
  simp only [ray_add, A.orbit_mul]
  exact hr

/- The Hamiltonian contraction evaluated on Jv identifies the complexified
infinitesimal action with the gradient of the real velocity potential. -/
private lemma momentGradient (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (ξ : P.lie (A.stabilizer Ω)) (k : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    metricOf n (Ω c z) (A.field c (Complex.I • (ξ : E)) z) =
      fderiv ℝ (realPotential (M.potential R (Complex.I • (ξ : E))) k ∘ c.param) z := by
  rw [realDiff (M.potential_smooth R (Complex.I • (ξ : E))) k c z hz]
  apply ContinuousLinearMap.ext
  intro v
  have hc := M.contraction R (Complex.I • (ξ : E)) c z hz hΩ (Complex.I • v)
  rw [imaginary_axis, ← mul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg] at hc
  have hm : metricOf n (Ω c z) (A.field c (Complex.I • (ξ : E)) z) v =
      Ω c z (A.field c (Complex.I • (ξ : E)) z) (Complex.I • v) := by
    first | rfl | rw [metricOf_apply]
  rw [hm, hc, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma centeredConstant {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : Z → ℝ) : ∃ k : ℝ, (∫ z, f z - k ∂μ) = 0 := by
  by_cases hf : Integrable f μ
  · by_cases h1 : Integrable (fun _ : Z => (1 : ℝ)) μ
    · by_cases h0 : μ univ = 0
      · have he : μ = 0 := by
          apply Measure.ext
          intro s _
          exact le_antisymm ((measure_mono (subset_univ s)).trans h0.le) bot_le
        subst μ
        exact ⟨0, by simp⟩
      have hfin : μ univ < ⊤ := by
        simpa [HasFiniteIntegral, lintegral_const] using h1.2
      have hp : 0 < μ.real univ := ENNReal.toReal_pos h0 hfin.ne
      have hi (a : ℝ) : Integrable (fun _ : Z => a) μ := by
        simpa only [mul_one] using h1.const_mul a
      refine ⟨(∫ z, f z ∂μ) / μ.real univ, ?_⟩
      rw [integral_sub hf (hi _), integral_const, smul_eq_mul, sub_eq_zero]
      field_simp [hp.ne'] <;> ring
    · refine ⟨1, integral_undef ?_⟩
      intro h
      apply h1
      have hh : Integrable (fun z => f z - (f z - 1)) μ := hf.sub h
      simpa only [sub_sub_cancel] using hh
  · exact ⟨0, by simpa only [sub_zero] using integral_undef hf⟩

/-- The supremum of the chart measures restricts to the actual chart
measure on each patch. The density in `chartMass_apply` is the square
root of the absolute determinant of the real metric matrix, as in
`inducedOrbitGeodesics`. -/
private lemma volumeOnPatch {Ω : Forms n Y} (hΩ : Kahler Ω)
    (c : Patch n Y) (S : Set Y) (hS : MeasurableSet S)
    (hSc : S ⊆ c.param '' c.dom) :
    volumeOf Ω S = ∫⁻ x in parameterSet c S,
      ENNReal.ofReal (Orbit.density (Ω c (realFrame n x))) := by
  rw [← chartMass_apply Ω c hS]
  refine le_antisymm ?_ (chartMass_le Ω c S)
  have hb : volumeOf Ω ≤ chartMass Ω c + (volumeOf Ω).restrict Sᶜ := by
    unfold volumeOf
    apply sSup_le
    rintro _ ⟨d,rfl⟩
    apply Measure.le_iff.mpr
    intro T hT
    rw [Measure.add_apply, Measure.restrict_apply hT]
    have hsub : T ∩ S ⊆ c.param '' c.dom := fun _ hx => hSc hx.2
    calc
      chartMass Ω d T = chartMass Ω d (T ∩ S) + chartMass Ω d (T ∩ Sᶜ) :=
        (measure_inter_add_diff T hS).symm
      _ ≤ chartMass Ω c T + volumeOf Ω (T ∩ Sᶜ) :=
        add_le_add
          ((chartMass_compare hΩ d c (hT.inter hS) hsub).trans
            (measure_mono inter_subset_left))
          (chartMass_le Ω d (T ∩ Sᶜ))
  simpa [Measure.add_apply, Measure.restrict_apply hS] using hb S

end HamiltonianFlow

open HamiltonianFlow Orbit

/-- Every translated imaginary exponential has smooth centered velocity
and zero Mabuchi covariant acceleration at every real time. -/
theorem hamiltonianImaginaryFlowGeodesic
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (P : LieChart G E) (A : HolAction P n Y)
    (Ω : Forms n Y) (hω : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω) :
    Nonempty P.Exponential ∧
    ∃ B : Forms n Y → Correction n Y, (∀ η, IsMabuchiConnection η (B η)) ∧
      ∀ (L : P.Exponential) (g : G) (ξ : P.lie (A.stabilizer Ω)),
        let γ : ℝ → Forms n Y := fun t =>
          A.orbit Ω (g * L.exp (t • (Complex.I • (ξ : E))))
        ∃ u : ℝ → Y → ℝ,
          (∀ t : ℝ, Kahler (γ t)) ∧
          (∀ c : Patch n Y, ContDiffOn ℝ ∞
            (fun p : ℝ × Coord n => γ p.1 c p.2) (univ ×ˢ c.dom)) ∧
          SmoothAlong (n := n) univ u ∧
          (∀ t : ℝ, SmoothPotential (n := n) (u t) ∧
            IsFiniteMeasure (volumeOf (γ t)) ∧
            (∀ S : Set Y, IsOpen S → S.Nonempty → 0 < volumeOf (γ t) S) ∧
            (∀ (c : Patch n Y) (S : Set Y), MeasurableSet S →
              S ⊆ c.param '' c.dom →
              volumeOf (γ t) S = ∫⁻ x in parameterSet c S,
                ENNReal.ofReal (Orbit.density (γ t c (realFrame n x)))) ∧
            (∫ y, u t y ∂volumeOf (γ t)) = 0) ∧
          (∀ (t : ℝ) (c : Patch n Y) (z : Coord n), z ∈ c.dom →
            (∀ v w : Coord n, HasDerivAt (fun s => γ s c z v w)
              (2 * ddc (u t) c z v w) t) ∧
            ∃ W : Coord n, metricOf n (γ t c z) W = fderiv ℝ (u t ∘ c.param) z ∧
              HasDerivAt (fun s => u s (c.param z))
                (fderiv ℝ (u t ∘ c.param) z W) t) ∧
          (∀ t : ℝ, covariant gradientAction γ u u t = 0) ∧
          ∀ η : Forms n Y, H0 η Ω → ∃ v : ℝ → Y → ℝ,
            (∃ k : ℝ, ∀ t y, v t y = u t y - k) ∧
            FormCurve η univ γ v ∧ TangentAlong univ γ v ∧
            ∀ t : ℝ, covariant gradientAction γ v v t = 0 ∧
              covariant (B η) γ v v t = 0 ∧
              RepresentsCovariantDerivative (B η) γ v v t 0 := by
  let B (η : Forms n Y) := Classical.choose (mabuchiDerivativeOnPotentials η)
  have spec (η : Forms n Y) := Classical.choose_spec (mabuchiDerivativeOnPotentials η)
  refine ⟨InducedOrbit.exponential_nonempty P, B, fun η => (spec η).1, ?_⟩
  intro L g ξ
  dsimp only
  let X : E := Complex.I • (ξ : E)
  let a := ray L g X
  let γ : ℝ → Forms n Y := fun s => A.orbit Ω (a s)
  let H := M.potential R X
  let U := fun (k t : ℝ) (y : Y) => realPotential H k ((A.back (a t)).e y)
  have hH : SmoothPotential (n := n) H := M.potential_smooth R X
  have hU (k t : ℝ) : SmoothPotential (n := n) (U k t) :=
    pulledSmooth A (a t) (realSmooth hH k)
  have hK (s : ℝ) : Kahler (γ s) := by
    let F := A.back (a s)
    refine ⟨fun c => hω.1 (move F c), ?_⟩
    intro c d z q hz hq hd he v w
    refine hω.2 (move F c) (move F d) z q hz hq hd ?_ v w
    filter_upwards [he] with x hx
    exact congrArg (fun y => F.e y) hx
  have rate (k s : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
      (v w : Coord n) : HasDerivAt (fun r => γ r c z v w)
        (2 * ddc (U k s) c z v w) s :=
    formRate A hω R M L g X s k c z hz v w
  /- The local first variation needs only the Kähler tensor and the
  coefficient derivative. No singular cohomology representative enters
  the calculation of the gradient or the acceleration. -/
  have variation (b : ℝ → ℝ) :=
    variationOnOpenCharts univ γ (fun s => U (b s) s)
      (by
        intro s _ c
        have hc := (hK s).1 c
        first
        | exact ((localKahler_iff_zeroExtended c.dom (γ s c)).mp hc).2
        | exact hc.2
        | exact hc)
      (fun s _ => (hK s).2) (fun s _ => (hU (b s) s).2)
      (fun s _ => rate (b s) s)
  /- Spatial differentials are independent of the centering scalar.
  Symmetry of the metric identifies the flow derivative with the
  gradient correction in the Mabuchi connection. -/
  have flat (b : ℝ → ℝ) (k t : ℝ) :
      covariant gradientAction γ (fun s => U (b s) s) (U k) t = 0 := by
    have hdata := (variation b).2.2 t (mem_univ t)
    have hv : FirstVariation γ (U (b t) t) t := by
      refine ⟨hK t,hU (b t) t,?_,?_⟩
      · intro c z hz
        exact (hdata c z hz).2.2.1
      · intro c z hz
        exact (hdata c z hz).2.2.2.2.1
    have atPoint (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
        covariant gradientAction γ (fun s => U (b s) s) (U k) t (c.param z) = 0 := by
      let d := move (A.back (a t)) c
      let W := A.field d X z
      let Z := IntegralTransport.field (γ t) (U (b t) t) c z
      let D := fderiv ℝ (U (b t) t ∘ c.param) z
      let Dk := fderiv ℝ (U k t ∘ c.param) z
      have hD : Dk = D := by
        change fderiv ℝ (realPotential H k ∘ d.param) z =
          fderiv ℝ (realPotential H (b t) ∘ d.param) z
        rw [realDiff hH k d z hz, realDiff hH (b t) d z hz]
      have hw : metricOf n (γ t c z) W = D :=
        momentGradient A hω R M ξ (b t) d z hz
      have hfield : metricOf n (γ t c z) Z = D := (hdata c z hz).2.1
      have hrate : HasDerivAt (fun r => U k r (c.param z)) (Dk W) t :=
        movingRate A L g X (realSmooth hH k) t c z hz
      have hgrad : gradientAction (γ t) (U (b t) t) (U k t) (c.param z) = Dk Z :=
        action_in_chart hv (patchDiff (hU k t)) c hz
      change deriv (fun r => U k r (c.param z)) t -
        gradientAction (γ t) (U (b t) t) (U k t) (c.param z) = 0
      rw [hrate.deriv, hgrad, hD, sub_eq_zero]
      calc
        D W = metricOf n (γ t c z) Z W := by rw [hfield]
        _ = metricOf n (γ t c z) W Z := (hdata c z hz).1 Z W
        _ = D Z := by rw [hw]
    funext y
    obtain ⟨c, z, hz, hzy⟩ := (variation b).1 y
    rw [← hzy]
    exact atPoint c z hz
  refine ⟨U 0, hK, formRegular A hω L g X,
    smoothFunction A L g X (realSmooth hH 0), ?_, ?_, flat (fun _ => 0) 0, ?_⟩
  · intro t
    refine ⟨hU 0 t, volume_finite (hK t),
      fun S ho hn => volume_positive (hK t) ho hn, volumeOnPatch (hK t), ?_⟩
    have hn : (∫ y, H y ∂volumeOf Ω) = 0 := M.tangent_normalized R hω X
    have hp : (∫ y, realPotential H 0 y ∂volumeOf Ω) = 0 := by
      simp only [realPotential, sub_zero, integral_const_mul, hn, mul_zero]
    have hm := integral_move (A.back (a t)) Ω (realSmooth hH 0).1
    first
    | exact hm.trans hp
    | exact hm.symm.trans hp
  · intro t c z hz
    let d := move (A.back (a t)) c
    exact ⟨rate 0 t c z hz, A.field d X z,
      momentGradient A hω R M ξ 0 d z hz,
      movingRate A L g X (realSmooth hH 0) t c z hz⟩
  /- In any reference class containing ω we recover the normalized
  connection representative of the library using the same flow. -/
  intro η hη
  have rule := (spec η).2
  have hclass (s : ℝ) : H0 η (γ s) := by
    have h := (A.j hη (project (A.stabilizer Ω) (a s))).property
    rw [A.j_project] at h
    exact h
  have mkCurve (b : ℝ → ℝ)
      (hb : ∀ t, (∫ y, U (b t) t y ∂dV (γ t)) = 0) :
      FormCurve η univ γ (fun t => U (b t) t) := by
    refine ⟨fun s _ => hclass s, formRegular A hω L g X,
      fun s _ => ⟨hU (b s) s,hb s⟩, ?_⟩
    intro s _
    exact rate (b s) s
  /- Integral transport proves conservation of the mean. Initially
  choose centers separately on each slice to apply the volume variation
  theorem. Only the potential with fixed initial center is differentiated. -/
  have hcenter (s : ℝ) : ∃ k : ℝ, (∫ y, U k s y ∂dV (γ s)) = 0 :=
    centeredConstant (dV (γ s)) (fun y => (1 / 2 : ℝ) * H ((A.back (a s)).e y))
  let b := fun s => Classical.choose (hcenter s)
  have hb (s : ℝ) : (∫ y, U (b s) s y ∂dV (γ s)) = 0 :=
    Classical.choose_spec (hcenter s)
  let k := b 0
  have hcurve := mkCurve b hb
  have hu : SmoothAlong (n := n) univ (U k) :=
    smoothFunction A L g X (realSmooth hH k)
  let m : ℝ → ℝ := fun t => ∫ y, U k t y ∂dV (γ t)
  have dm (s : ℝ) : HasDerivAt m 0 s := by
    have hv : HasDerivAt m
        (∫ y, covariant gradientAction γ (fun r => U (b r) r) (U k) s y ∂dV (γ s)) s :=
      hasDerivAt_kahlerIntegral univ η γ (fun r => U (b r) r) (U k)
        hcurve.inClass hcurve.regular (fun t ht => (hcurve.velocity t ht).1)
        (fun t ht => (hcurve.velocity t ht).2) hcurve.rate hu s univ_mem
    rw [flat b k s] at hv
    simpa only [Pi.zero_apply, integral_zero] using hv
  have hm (s : ℝ) : (∫ y, U k s y ∂dV (γ s)) = 0 := by
    have he : m s = m 0 := is_const_of_deriv_eq_zero
      (show Differentiable ℝ m from fun t => (dm t).differentiableAt)
      (fun t => (dm t).deriv) s 0
    exact he.trans (hb 0)
  have hc : FormCurve η univ γ (U k) := mkCurve (fun _ => k) hm
  have ht : TangentAlong univ γ (U k) := ⟨hu, fun s _ => hm s⟩
  refine ⟨U k, ⟨k, ?_⟩, hc, ht, ?_⟩
  · intro t y
    simp only [U, realPotential, sub_zero]
  intro t
  have hz : covariant gradientAction γ (U k) (U k) t = 0 :=
    flat (fun _ => k) k t
  have h := rule univ γ (U k) (U k) hc ht t univ_mem
  refine ⟨hz, h.1.trans hz, ?_⟩
  rw [← hz]
  exact h.2.2.1

end ComplexFiberBundle.Geometry.Mabuchi
end