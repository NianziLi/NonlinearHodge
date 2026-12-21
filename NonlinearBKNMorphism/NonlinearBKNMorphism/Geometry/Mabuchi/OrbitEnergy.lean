import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialClassConnection
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitEquation
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactTests
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeComparison
/-!
Li–Sheng, Proposition 5.27, Section 5. Coordinates on the full space
use the centered velocity potential of `MabuchiDerivativeOnPotentials`. The real convention for
the velocity is half the derivative of the potential in the paper.
The first variation below differentiates the genuine integral over Y,
with no restriction to variations along the orbit.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {η Ω : Forms n Y} {u v w : Y → ℝ}

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma twice_smooth (hu : SmoothPotential (n := n) u) :
    SmoothPotential (n := n) ((2:ℝ) • u) :=
  ⟨continuous_const.smul hu.1,fun c => contDiffOn_const.smul (hu.2 c)⟩

lemma twice_ddc (hu : SmoothPotential (n := n) u) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ddc ((2:ℝ) • u) c z a b = 2 * ddc u c z a b := by
  have hs := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) z := hs.fderiv_right (by simp)
  have he : fderiv ℝ (fderiv ℝ (((2:ℝ) • u) ∘ c.param)) z =
      (2:ℝ) • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.const_smul (2:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact ((patchDiff hu c x hx).hasFDerivAt.const_smul (2:ℝ)).fderiv
  simp only [ddc,he,smul_apply,smul_eq_mul]
  ring

variable [ConnectedSpace Y]

lemma twice_coordinates (h : PotentialClass η Ω) (hu : SmoothPotential (n := n) u)
    (hw : SmoothPotential (n := n) w)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc w c z a b = 2 * ddc u c z a b) :
    ∃ k : ℝ, ∀ y, w y = 2 * u y + k := by
  let r := w - (2:ℝ) • u
  have hk := (ClassGeometry.kernelFromKahler Ω h.2.1 r (smoothSub hw (twice_smooth hu))).1
  have hz : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, 2 * ddc r c z a b = 0 := by
    intro c z hz a b
    rw [realDDC_sub hw (twice_smooth hu) c z hz,he c z hz,twice_ddc hu c z hz,sub_self]
  obtain ⟨x⟩ : Nonempty Y := inferInstance
  refine ⟨r x,fun y => ?_⟩
  have hm : y ∈ connectedComponent x := by
    have hp : IsPreconnected (Set.univ : Set Y) := (inferInstance : PreconnectedSpace Y).1
    exact hp.subset_connectedComponent (Set.mem_univ x) (Set.mem_univ y)
  have hy : w y - 2 * u y = r x := hk.mp hz x y hm
  exact (sub_eq_iff_eq_add'.mp hy)

omit [ConnectedSpace Y] in
lemma pairing_twice (h : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hv : NormalAt Ω v) (he : ∃ k : ℝ, ∀ y, w y = 2 * u y + k) :
    potentialMetric Ω w v = 2 * potentialMetric Ω u v := by
  obtain ⟨k,hk⟩ := he
  have heq : (fun y => w y * v y) = fun y => 2 * (u y * v y) + k * v y := by
    funext y
    rw [hk]
    ring
  unfold potentialMetric
  have h1 : Integrable (fun y => 2 * (u y * v y)) (dV Ω) :=
    continuous_integrable h (continuous_const.mul (hu.1.mul hv.1.1))
  have h2 : Integrable (fun y => k * v y) (dV Ω) :=
    continuous_integrable h (continuous_const.mul hv.1.1)
  rw [heq,integral_add h1 h2,integral_const_mul,integral_const_mul,hv.2,mul_zero,add_zero]

section Curve
variable {S : Set ℝ} {γ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

lemma speed_coordinates (h : ClassGeometry.FormCurve η S γ U) (hs : S ∈ 𝓝 (0:ℝ))
    (hw : AmbientSpeed γ w) :
    ∃ k : ℝ, ∀ y, w y = 2 * U 0 y + k := by
  have h0 := mem_of_mem_nhds hs
  apply twice_coordinates (h.inClass 0 h0) (h.velocity 0 h0).1 hw.1
  intro c z hz a b
  exact (hw.2.2 c z hz a b).unique (h.rate 0 h0 c z hz a b)

/-- The ambient acceleration used in the orbit calculation agrees with
the covariant derivative of the varying potential, in the actual
potential quotient by constants. -/
lemma acceleration_coordinates (h : ClassGeometry.FormCurve η S γ U) (hs : S ∈ 𝓝 (0:ℝ))
    (hu : SmoothAlong (n := n) S U) (hw : AmbientAcceleration γ w) :
    ∃ k : ℝ, ∀ y, w y = 2 * covariant gradientAction γ U U 0 y + k := by
  have h0 := mem_of_mem_nhds hs
  have ht : TangentAlong S γ U := ⟨hu,fun s h₁ => (h.velocity s h₁).2⟩
  have hd := ClassGeometry.formDerivative h ht hs
  obtain ⟨hw',_,p,hp,_,hv,ha⟩ := hw
  apply twice_coordinates (h.inClass 0 h0) hd.1.1 hw'
  have he : SameTangent (n := n) p (U 0) :=
    fun c z hz a b => (hv c z hz a b).unique (h.rate 0 h0 c z hz a b)
  have hg := ClassGeometry.gradientRespects (h.inClass 0 h0) hp (h.velocity 0 h0).1
    hp (h.velocity 0 h0).1 he he
  intro c z hz a b
  have hjet : deriv (fun s => γ s c z a b) =ᶠ[𝓝 0]
      fun s => 2 * ddc (U s) c z a b := by
    filter_upwards [hs] with s h₁
    exact (h.rate s h₁ c z hz a b).deriv
  rw [← ha c z hz a b,hjet.deriv_eq,(hd.2 c z hz a b).deriv,hg,add_sub_cancel_right]

end Curve

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y] in
lemma pairing_swap (Ω : Forms n Y) (u v : Y → ℝ) :
    potentialMetric Ω u v = potentialMetric Ω v u := by
  unfold potentialMetric
  simp only [mul_comm]

/-- Pointwise first variation for the diagonal spatial term. The two
parameters s,t are a source-coordinate line and the independent variation
parameter. The initial curve need not be geodesic. -/
theorem diagonal_variation {S T : Set ℝ}
    {F : ℝ → ℝ → Forms n Y} {U V : ℝ → ℝ → Y → ℝ}
    (h : ClassGeometry.FormSurface η S T F U V) (hs : (0:ℝ) ∈ S) (ht : (0:ℝ) ∈ T)
    (hu : SmoothAlong (n := n) S (fun s => U s 0))
    (hw : AmbientAcceleration (fun s => F s 0) w) :
    HasDerivAt (fun t => potentialMetric (F 0 t) (U 0 t) (U 0 t))
      (2 * deriv (fun s => potentialMetric (F s 0) (U s 0) (V s 0)) 0 -
      potentialMetric (F 0 0) w (V 0 0)) 0 := by
  have hs' := h.openS.mem_nhds hs
  have ht' := h.openT.mem_nhds ht
  have he := acceleration_coordinates (h.ds 0 ht) hs' hu hw
  have hn := (ClassGeometry.normalCovariant (h.ds 0 ht)
    (show TangentAlong S (fun s => F s 0) (fun s => U s 0) from
      ⟨hu,fun s hs => ((h.ds 0 ht).velocity s hs).2⟩) hs').1
  have hpair := pairing_twice ((h.dt 0 hs).inClass 0 ht).2.1 hn
    ((h.dt 0 hs).velocity 0 ht) he
  have htor := (ClassGeometry.gradientTorsionFree η S T F U V h 0 hs 0 ht).2 inferInstance
  have hswap := pairing_swap (F 0 0) (U 0 0)
    (covariant gradientAction (F 0) (V 0) (U 0) 0)
  have hdiff := (ClassGeometry.metricRule (h.dt 0 hs) (h.ut 0 hs) (h.ut 0 hs) ht')
  convert hdiff using 1
  rw [
      (ClassGeometry.metricRule (h.ds 0 ht) hu (h.vs 0 ht) hs').deriv,hpair,htor,hswap]
  ring

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

def energyTerm (B : MetricAtlas d μ) (i : S) (E : ℝ → Rn d → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, B.g i (B.c i i) a b / 2 *
    (E t (unitVec a + unitVec b) - E t (unitVec a) - E t (unitVec b))

def Jdir (J : Rn d → Rn d →L[ℝ] ℝ) (z v w : Rn d) :=
  fderiv ℝ (fun y => J y w) z v

lemma add_dir (J : Rn d → Rn d →L[ℝ] ℝ) (z v w : Rn d)
    (hj : ∀ u, ContDiffAt ℝ ∞ (fun y => J y u) z) :
    Jdir J z (v+w) (v+w) - Jdir J z v v - Jdir J z w w =
      Jdir J z v w + Jdir J z w v := by
  have hf : (fun y => J y (v+w)) = ((fun y => J y v) + (fun y => J y w)) := by
    funext y
    rw [map_add]
    rfl
  have h := ((hj v).differentiableAt (by simp)).hasFDerivAt.add
    ((hj w).differentiableAt (by simp)).hasFDerivAt
  unfold Jdir
  rw [hf,h.fderiv,map_add]
  simp only [add_apply]
  ring

lemma trace_identity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Λ : V →ₗ[ℝ] ℝ) (B : MetricAtlas d μ) (i : S)
    (J : Rn d → Rn d →L[ℝ] ℝ) (D Q : Rn d → V) (E : ℝ → Rn d → ℝ)
    (hj : ∀ v, ContDiffAt ℝ ∞ (fun y => J y v) (B.c i i))
    (hD : ∀ v, Λ (D v) = 2 * J (B.c i i) v)
    (hQ : ∀ v, HasDerivAt (fun t => E t v)
      (2 * Jdir J (B.c i i) v v - Λ (Q v)) 0) :
    HasDerivAt (energyTerm B i E)
      (2 * ((B.rho i (B.c i i))⁻¹ * ∑ a, ∑ b, (
        fderiv ℝ (B.coefficient i a b) (B.c i i) (unitVec a) * J (B.c i i) (unitVec b) +
        B.rho i (B.c i i) * B.g i (B.c i i) a b *
          Jdir J (B.c i i) (unitVec a) (unitVec b))) -
        Λ (tension B i D Q)) 0 := by
  let z := B.c i i
  let g := B.g i z
  let r := B.rho i z
  let q (v : Rn d) := 2 * Jdir J z v v - Λ (Q v)
  let p := fun a b => g a b / 2 * (q (unitVec a + unitVec b) - q (unitVec a) - q (unitVec b))
  have hd : HasDerivAt (energyTerm B i E) (∑ a, ∑ b, p a b) 0 := by
    unfold energyTerm
    apply dSum
    intro a
    apply dSum
    intro b
    exact (((hQ (unitVec a + unitVec b)).sub (hQ (unitVec a))).sub
      (hQ (unitVec b))).const_mul _
  let w := fun a b => g a b * (Jdir J z (unitVec a) (unitVec b) -
    Jdir J z (unitVec b) (unitVec a))
  have hz : z ∈ (B.c i).target := (B.c i).map_source (B.center i)
  have hr : r ≠ 0 := (B.rho_pos i z hz).ne'
  have hw : (∑ a, ∑ b, w a b) = 0 := by
    have he : (∑ a, ∑ b, w a b) = -(∑ a, ∑ b, w a b) := by
      calc
        _ = ∑ b, ∑ a, w a b := Finset.sum_comm
        _ = _ := by
          simp only [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro a _
          dsimp only [w,g]
          rw [B.symm i z hz a b]
          ring
    linarith
  convert hd using 1
  rw [← add_zero (∑ a, ∑ b, p a b),← hw]
  simp only [tension,map_sum,map_add,map_sub,map_smul,smul_eq_mul,hD,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he := add_dir J z (unitVec a) (unitVec b) hj
  dsimp only [w,p,q,g,r,z] at *
  rw [show Jdir J (B.c i i) (unitVec a+unitVec b) (unitVec a+unitVec b) =
      Jdir J (B.c i i) (unitVec a) (unitVec b) +
      Jdir J (B.c i i) (unitVec b) (unitVec a) +
      Jdir J (B.c i i) (unitVec a) (unitVec a) +
      Jdir J (B.c i i) (unitVec b) (unitVec b) by linarith only [he]]
  field_simp
  ring

section
variable {W : Set ℝ} {γ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

lemma normalized_twice (h : Kahler Ω) (hu : NormalAt Ω u)
    (hw : SmoothPotential (n := n) w) (hw' : (∫ y, w y ∂volumeOf Ω) = 0)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc w c z a b = 2 * ddc u c z a b) :
    w = (2 : ℝ) • u := by
  apply normalizedPotential_unique h _ _ hw (twice_smooth hu.1) hw'
  · change (∫ y, (2 : ℝ) * u y ∂volumeOf Ω) = 0
    rw [VolumeComparison.volumeOf_eq_dV h,integral_const_mul,hu.2,mul_zero]
  · intro c z hz a b
    rw [he c z hz,twice_ddc hu.1 c z hz]

theorem speed_normalized (h : ClassGeometry.FormCurve η W γ U) (hs : W ∈ 𝓝 (0:ℝ))
    (hw : AmbientSpeed γ w) : w = (2:ℝ) • U 0 := by
  have h0 := mem_of_mem_nhds hs
  apply normalized_twice (h.inClass 0 h0).2.1 (h.velocity 0 h0) hw.1 hw.2.1
  intro c z hz a b
  exact (hw.2.2 c z hz a b).unique (h.rate 0 h0 c z hz a b)

theorem acceleration_normalized (h : ClassGeometry.FormCurve η W γ U) (hs : W ∈ 𝓝 (0:ℝ))
    (hu : SmoothAlong (n := n) W U) (hw : AmbientAcceleration γ w) :
    w = (2:ℝ) • covariant gradientAction γ U U 0 := by
  have h0 := mem_of_mem_nhds hs
  have ht : TangentAlong W γ U := ⟨hu,fun s h₁ => (h.velocity s h₁).2⟩
  have hd := ClassGeometry.formDerivative h ht hs
  obtain ⟨hw',hw'',p,hp,_,hv,ha⟩ := hw
  apply normalized_twice (h.inClass 0 h0).2.1 hd.1 hw' hw''
  have he : SameTangent (n := n) p (U 0) :=
    fun c z hz a b => (hv c z hz a b).unique (h.rate 0 h0 c z hz a b)
  have hg := ClassGeometry.gradientRespects (h.inClass 0 h0) hp (h.velocity 0 h0).1
    hp (h.velocity 0 h0).1 he he
  intro c z hz a b
  have hjet : deriv (fun s => γ s c z a b) =ᶠ[𝓝 0]
      fun s => 2 * ddc (U s) c z a b := by
    filter_upwards [hs] with s h₁
    exact (h.rate s h₁ c z hz a b).deriv
  rw [← ha c z hz a b,hjet.deriv_eq,(hd.2 c z hz a b).deriv,hg,add_sub_cancel_right]
end

lemma div_flux (B : MetricAtlas d μ) (J : S → Rn d → Rn d →L[ℝ] ℝ) (i : S)
    (hj : ∀ v, ContDiffAt ℝ ∞ (fun y => J i y v) (B.c i i)) :
    B.divergence (ChartCurrent.flux B J) i =
    (B.rho i (B.c i i))⁻¹ * ∑ a, ∑ b, (
      fderiv ℝ (B.coefficient i a b) (B.c i i) (unitVec a) * J i (B.c i i) (unitVec b) +
      B.rho i (B.c i i) * B.g i (B.c i i) a b *
        Jdir (J i) (B.c i i) (unitVec a) (unitVec b)) := by
  let z := B.c i i
  have hz : z ∈ (B.c i).target := (B.c i).map_source (B.center i)
  have dc (a b : Fin d) : ContDiffAt ℝ ∞ (B.coefficient i a b) z :=
    (B.rho_smooth i z hz).mul (B.smooth i z hz a b)
  unfold MetricAtlas.divergence MetricAtlas.divIn MetricAtlas.divAt
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change fderiv ℝ (fun y => ∑ b, B.coefficient i a b y * J i y (unitVec b)) z (unitVec a) = _
  rw [dirSum (f := fun b y => B.coefficient i a b y * J i y (unitVec b))
    (fun b => (dc a b).mul (hj (unitVec b)))]
  apply Finset.sum_congr rfl
  intro b _
  exact ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.dirMul ((dc a b).differentiableAt (by simp))
    ((hj (unitVec b)).differentiableAt (by simp)) _

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

def pairFunctional (I : Induced A Ω R) (q : G ⧸ A.stabilizer Ω)
    (hv : NormalAt (formOrbit A Ω q) v) : P.lie (A.stabilizer Ω) →ₗ[ℝ] ℝ where
  toFun b := potentialMetric (formOrbit A Ω q) (I.D q b) v
  map_add' a b := by
    have hi b : Integrable (fun y => I.D q b y * v y) (dV (formOrbit A Ω q)) :=
      continuous_integrable (I.inClass q).2.1 ((I.normalized q b).1.1.mul hv.1.1)
    simp only [map_add,potentialMetric,Pi.add_apply,add_mul]
    exact integral_add (hi a) (hi b)
  map_smul' r b := by
    simp only [map_smul,potentialMetric,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
      integral_const_mul]

variable {C : SheetCover B Γ U}

def basePoint (C : SheetCover B Γ U) (i : S) := C.lift i (B.c i i)

lemma basePoint_proj (C : SheetCover B Γ U) (i : S) : C.proj (basePoint C i) = i :=
  (C.inverse i _ ((B.c i).map_source (B.center i))).trans ((B.c i).left_inv (B.center i))

/-- Local representatives of a smooth variation, evaluated on every
source coordinate line at the chosen point. T and W may depend on the
direction. E is the squared speed in that direction and J is the
pullback pairing with the variation field. -/
def Evaluations (η : Forms n Y) (C : SheetCover B Γ U)
    (F : ℝ → U → Forms n Y) (i : S)
    (e : ℝ → Rn d → ℝ) (J : Rn d → Rn d →L[ℝ] ℝ) (V : Y → ℝ) : Prop :=
  ∀ v : Rn d, ∃ (W T : Set ℝ) (p q : ℝ → ℝ → Y → ℝ),
    (0:ℝ) ∈ W ∧ (0:ℝ) ∈ T ∧
    ClassGeometry.FormSurface η W T (fun s t => F t (ray C (basePoint C i) v s)) p q ∧
    SmoothAlong (n := n) W (fun s => p s 0) ∧ q 0 0 = V ∧
    (∀ᶠ t in 𝓝 (0:ℝ), e t v =
      potentialMetric (F t (ray C (basePoint C i) v 0)) (p 0 t) (p 0 t)) ∧
    (∀ᶠ s in 𝓝 (0:ℝ), J (B.c i i + s • v) v =
      potentialMetric (F 0 (ray C (basePoint C i) v s)) (p s 0) (q s 0))

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y] in
lemma evaluated_tangent {F : ℝ → U → Forms n Y} {i : S}
    {e : ℝ → Rn d → ℝ} {J : Rn d → Rn d →L[ℝ] ℝ} {V : Y → ℝ}
    (h : Evaluations η C F i e J V) : NormalAt (F 0 (basePoint C i)) V := by
  obtain ⟨W,T,p,q,hs,ht,hF,_,he,_⟩ := h 0
  have h' : NormalAt (F 0 (ray C (basePoint C i) 0 0)) (q 0 0) :=
    (hF.dt 0 hs).velocity 0 ht
  rwa [ray_zero,he] at h'

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

theorem derivative_density (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {f : U → G ⧸ A.stabilizer Ω} {F : ℝ → U → Forms n Y}
    (hf : IntrinsicEquation C R I.m f) (h0 : F 0 = formOrbit A Ω ∘ f)
    {i : S} {e : ℝ → Rn d → ℝ} {J : S → Rn d → Rn d →L[ℝ] ℝ} {V : Y → ℝ}
    (hV : Evaluations Ω C F i e (J i) V)
    (hj : ∀ v, ContDiffAt ℝ ∞ (fun y => J i y v) (B.c i i)) :
    HasDerivAt (energyTerm B i e) (2 * B.divergence (ChartCurrent.flux B J) i) 0 := by
  let x := basePoint C i
  have hn : NormalAt (formOrbit A Ω (f x)) V := by
    have hn := evaluated_tangent hV
    rw [h0] at hn
    exact hn
  let Λ := pairFunctional I (f x) hn
  obtain ⟨D,Q,hD,hQ,ht⟩ := hf x
  rw [show C.proj x = i from basePoint_proj C i] at ht
  have hd (v : Rn d) : Λ (D v) = 2 * J i (B.c i i) v := by
    obtain ⟨W,T,p,q,hs,ht,hF,_,he,_,hj⟩ := hV v
    have hspeed : AmbientSpeed (fun s => F 0 (ray C x v s)) (I.D (f x) (D v)) := by
      rw [h0]
      have hq := I.differential (hD v)
      change Velocity (fun s => (formOrbit A Ω ∘ f) (ray C x v s))
        (ddc (I.D (f (ray C x v 0)) (D v))) at hq
      rw [ray_zero] at hq
      refine ⟨(I.normalized _ _).1,?_,hq⟩
      simp only [Function.comp_apply,ray_zero]
      exact (I.normalized _ _).2
    have heq := speed_coordinates (hF.ds 0 ht) (hF.openS.mem_nhds hs) hspeed
    have hj' := hj.self_of_nhds
    rw [zero_smul,add_zero,ray_zero,he,h0] at hj'
    rw [hj']
    exact pairing_twice (I.inClass (f x)).2.1 ((hF.ds 0 ht).velocity 0 hs).1 hn heq
  have hq (v : Rn d) : HasDerivAt (fun t => e t v)
      (2 * Jdir (J i) (B.c i i) v v - Λ (Q v)) 0 := by
    obtain ⟨W,T,p,q,hs,ht,hF,hu,he,he',hj'⟩ := hV v
    have hacc : AmbientAcceleration (fun s => F 0 (ray C x v s)) (I.D (f x) (Q v)) := by
      rw [h0]
      have ha := identify_accelerations h M I (hQ v)
      change AmbientAcceleration (fun s => (formOrbit A Ω ∘ f) (ray C x v s))
        (I.D (f (ray C x v 0)) (Q v)) at ha
      rwa [ray_zero] at ha
    have hvar := (diagonal_variation hF hs ht hu hacc).congr_of_eventuallyEq he'
    have hdir : Jdir (J i) (B.c i i) v v =
        deriv (fun s => potentialMetric (F 0 (ray C (basePoint C i) v s)) (p s 0) (q s 0)) 0 :=
      (dirHas ((hj v).differentiableAt (by simp)) v).deriv.symm.trans
        (Filter.EventuallyEq.deriv_eq hj')
    rw [hdir]
    rw [ray_zero,he,h0] at hvar
    rw [h0]
    exact hvar
  have hr := trace_identity Λ B i (J i) D Q e hj hd hq
  rw [ht,map_zero,sub_zero,← div_flux B J i hj] at hr
  exact hr

open Equivariant
variable [T2Space S] [BorelSpace S] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Descent and local smoothness of the pairings of a variation.
J is a covector on S, with its usual change of coordinates. -/
structure VariationData (η : Forms n Y) (C : SheetCover B Γ U)
    (F : ℝ → U → Forms n Y) (e : S → ℝ → Rn d → ℝ)
    (J : S → Rn d → Rn d →L[ℝ] ℝ) (V : S → Y → ℝ) : Prop where
  evaluations : ∀ i, Evaluations η C F i (e i) (J i) (V i)
  regular : Families.Regular (fun t i => energyTerm B i (e i) t)
  smooth : ∀ i z, z ∈ (B.c i).target → ∀ v, ContDiffAt ℝ ∞ (fun y => J i y v) z
  change : ∀ i j s, s ∈ (B.c i).source → s ∈ (B.c j).source →
    ∀ v, J i (B.c i s) v = J j (B.c j s) (fderiv ℝ (B.tr i j) (B.c i s) v)

/-- Stationarity for an arbitrary ambient variation with compact change.
No restriction to the orbit at times t different from zero is imposed. -/
theorem compact_variation (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {f : U → G ⧸ A.stabilizer Ω} {F : ℝ → U → Forms n Y}
    (hf : IntrinsicEquation C R I.m f) (h0 : F 0 = formOrbit A Ω ∘ f)
    {e : S → ℝ → Rn d → ℝ} {J : S → Rn d → Rn d →L[ℝ] ℝ} {V : S → Y → ℝ}
    (hV : VariationData Ω C F e J V)
    {L : Set S} (hL : IsCompact L)
    (he : ∀ t i, i ∉ L → e i t = e i 0)
    (hj : ∀ i z, z ∈ (B.c i).target → (B.c i).symm z ∉ L → J i z = 0) :
    HasDerivAt (fun t => ∫ i, energyTerm B i (e i) t - energyTerm B i (e i) 0 ∂μ) 0 0 := by
  let r := fun t i => energyTerm B i (e i) t
  obtain ⟨hs,hc⟩ := ChartCurrent.chartCurrent B J hV.smooth hV.change
  obtain ⟨hd,ho,hi⟩ := B.integral_divergence hs hc hL (by
    intro i z hz hz' a
    simp [ChartCurrent.flux,hj i z hz hz'])
  have hdr : (fun i => deriv (fun t => r t i) 0) =
      fun i => 2 * B.divergence (ChartCurrent.flux B J) i := by
    funext i
    exact (derivative_density h M I hf h0 (hV.evaluations i)
      (hV.smooth i _ ((B.c i).map_source (B.center i)))).deriv
  have hr : Integrable (fun i => deriv (fun t => r t i) 0) μ := by
    rw [hdr]
    exact (hd.integrable_of_hasCompactSupport (compactSupport hL ho)).const_mul _
  have hoff : ∀ t i, i ∉ L → r t i = r 0 i := by
    intro t i hi
    simp only [r,energyTerm,he t i hi]
  have hv := Families.integralDerivative r hV.regular hL hoff hr
  rw [hdr,integral_const_mul,hi,mul_zero] at hv
  exact hv

/-- On a closed source this is the derivative of the total energy
itself. The scalar c allows for the conventional volume normalization
and the factor 4 from the potential coordinates. -/
theorem energy_variation [CompactSpace S] (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {f : U → G ⧸ A.stabilizer Ω} {F : ℝ → U → Forms n Y}
    (hf : IntrinsicEquation C R I.m f) (h0 : F 0 = formOrbit A Ω ∘ f)
    {e : S → ℝ → Rn d → ℝ} {J : S → Rn d → Rn d →L[ℝ] ℝ} {V : S → Y → ℝ}
    (hV : VariationData Ω C F e J V) (c : ℝ) :
    HasDerivAt (fun t => c * ∫ i, energyTerm B i (e i) t ∂μ) 0 0 := by
  have hv := compact_variation h M I hf h0 hV isCompact_univ (by simp) (by simp)
  let r := fun t i => energyTerm B i (e i) t
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Set.univ, ContinuousAt (Function.uncurry r) (t,s) := by
    apply Cutoff.tube isCompact_univ
    intro s _
    exact (hV.regular s).mono fun p hp => hp.1
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), Integrable (r t) μ := by
    filter_upwards [hg] with t ht
    have hc : Continuous (r t) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      exact (ht s (Set.mem_univ s)).comp (continuousAt_const.prodMk continuousAt_id)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr := (hv.add_const (∫ i, r 0 i ∂μ)).const_mul c
  rw [mul_zero] at hr
  apply hr.congr_of_eventuallyEq
  filter_upwards [hi] with t ht
  rw [integral_sub ht hi.self_of_nhds, sub_add_cancel]

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
